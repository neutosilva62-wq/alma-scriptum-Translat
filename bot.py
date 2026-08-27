import os
import re
import uuid
import json
import zipfile
import time
import html as html_lib
import asyncio
import urllib.parse
import urllib.request
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

from bs4 import BeautifulSoup, NavigableString, Comment, Doctype, Declaration, ProcessingInstruction
from ebooklib import epub, ITEM_DOCUMENT, ITEM_IMAGE

from telegram import Update, InlineKeyboardButton, InlineKeyboardMarkup, InputFile
from telegram.error import NetworkError, TimedOut
from telegram.ext import (
    ApplicationBuilder,
    CommandHandler,
    MessageHandler,
    CallbackQueryHandler,
    ContextTypes,
    filters,
)

BOT_TOKEN = os.getenv("BOT_TOKEN")

IDS_LIBERADOS = {
    8672397104,
    1130170420,
    0807437675,
}

BASE_DIR = Path(__file__).parent
TEMP_DIR = BASE_DIR / "temp"
TEMP_DIR.mkdir(exist_ok=True)

MARCA_IMAGEM = BASE_DIR / "alma_scriptum.png"

usuarios = {}
cancelamentos = set()

MERGE_LENGTH = 3800  # aumentado para dar mais contexto ao Google sem pesar demais
# O plugin Ebook Translator usa separador de parágrafo por duas quebras de linha.
# Mantemos isso para ficar mais parecido com o Calibre.
CALIBRE_SEPARATOR = "\n\n"
REQUEST_ATTEMPTS = 1
REQUEST_TIMEOUT = 15
REQUEST_INTERVAL = 0.005

CONFIGS = {
    "google_new": {"nome": "🌐 Google Free New", "workers": 10},
    "google_html": {"nome": "📄 Google Free HTML", "workers": 6},
    "google_old": {"nome": "🕰️ Google Free Old", "workers": 4},
}

SEP_TEMPLATE = "{{{{id_{}}}}}"


def usuario_liberado(user_id):
    return user_id in IDS_LIBERADOS


def limpar_nome(nome):
    return re.sub(r"[^a-zA-Z0-9_.-]", "_", nome)


def criar_nome_final(nome_original):
    nome = Path(nome_original).stem

    nome = nome.replace("_", " ")
    nome = nome.replace("-", " ")
    nome = re.sub(r"\s*\([^)]*\)", " ", nome)

    sujeiras = [
        r"z[\s\-_]*library[\s\._\-]*sk",
        r"z[\s\-_]*lib[\s\._\-]*sk",
        r"z[\s\-_]*lib",
        r"1lib[\s\._\-]*sk",
        r"1lib",
        r"sk",
        r"oceanofpdf[\s\._\-]*com",
        r"oceanofpdf",
        r"ocean pdf",
        r"pt[\s\-_]*br",
        r"ptbr",
        r"br[\s\-_]*pt[\s\-_]*br",
        r"\[pt-br\]",
        r"alma scriptum translate",
        r"alma scriptum",
        r"translate",
        r"traduzido",
        r"revisado",
    ]

    for item in sujeiras:
        nome = re.sub(item, " ", nome, flags=re.IGNORECASE)

    nome = re.sub(r"[,;:]+", " ", nome)
    nome = re.sub(r"\s+", " ", nome).strip()

    if not nome:
        nome = "Livro"

    return f"{nome} - [PT-BR] - Alma Scriptum.epub"


def nome_mecanismo(mecanismo):
    return CONFIGS.get(mecanismo, CONFIGS["google_new"])["nome"]


def teclado_principal():
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("🌐 Google New", callback_data="set_google_new")],
        [
            InlineKeyboardButton("📄 Google HTML", callback_data="set_google_html"),
            InlineKeyboardButton("🕰️ Google Old", callback_data="set_google_old"),
        ],
        [
            InlineKeyboardButton("🖼️ Marca", callback_data="marca"),
            InlineKeyboardButton("🛑 Cancelar", callback_data="cancelar"),
        ],
    ])


def barra_progresso(porcentagem):
    cheios = porcentagem // 10
    vazios = 10 - cheios
    return "🟩" * cheios + "⬜" * vazios


def texto_curto(texto, limite=420):
    texto = re.sub(r"\s+", " ", str(texto)).strip()
    if len(texto) > limite:
        return texto[:limite].strip() + "..."
    return texto


def substituir_sites_por_marca(texto):
    if not texto:
        return texto

    texto = str(texto)

    padroes = [
        r"Ocean\s*of\s*PDF\.?\s*com",
        r"OceanofPDF\.?\s*com",
        r"OceanPDF\.?\s*com",
        r"oceanofpdf\.com",
        r"oceanofpdf",
        r"OceanofPDF",
        r"Ocean\s*Of\s*PDF",
        r"Ocean\s*PDF",
        r"z[\s\-_]*library(?:\.[a-z]{2,})?",
        r"z[\s\-_]*lib(?:\.[a-z]{2,})?",
        r"zlib",
        r"1lib(?:\.[a-z]{2,})?",
        r"libgen(?:\.[a-z]{2,})?",
        r"anna['’]?s[\s\-_]*archive",
        r"https?://(?:www\.)?(?:oceanofpdf|z-library|z-lib|1lib|libgen|wattpad|img\.wattpad)[^\s<>'\"]*",
        r"www\.(?:oceanofpdf|z-library|z-lib|1lib|libgen|wattpad)[^\s<>'\"]*",
    ]

    for p in padroes:
        texto = re.sub(p, "", texto, flags=re.IGNORECASE)

    texto = re.sub(r"\b[A-Za-z0-9]{60,}\b", "", texto)
    texto = re.sub(r"\s+([,.!?;:])", r"\1", texto)
    texto = re.sub(r"\s{2,}", " ", texto)

    return texto.strip()


def revisar_texto_final(texto):
    """
    Pós-processamento mínimo, estilo Calibre.
    Aqui NÃO fazemos correções agressivas de tradução, porque isso pode piorar
    o sentido. Apenas limpamos entidades, sites e espaçamento quebrado.
    """
    if not texto:
        return texto

    texto = html_lib.unescape(str(texto))
    texto = substituir_sites_por_marca(texto)

    texto = texto.replace("&quot;", '"')
    texto = texto.replace("&#39;", "'")
    texto = texto.replace("&amp;", "&")

    texto = re.sub(r"\s+([,.!?;:])", r"\1", texto)
    texto = re.sub(r"([,.!?;:])([A-Za-zÀ-ÿ])", r"\1 \2", texto)
    texto = re.sub(r"([“\"])([A-Za-zÀ-ÿ])", r"\1 \2", texto)
    texto = re.sub(r"([A-Za-zÀ-ÿ])([”\"])", r"\1\2", texto)
    texto = re.sub(r"\s+", " ", texto)

    return texto.strip()


def detectar_contexto_original(texto):
    """Detecta contexto no texto original para corrigir ambiguidades."""
    t = str(texto or "").lower()

    armas = [
        "gun", "guns", "shot", "shots", "shoot", "shooting", "shooter",
        "fired", "firearm", "rifle", "pistol", "revolver", "bullet",
        "bullets", "trigger", "barrel", "ammo", "weapon", "weapons",
        "aim", "aimed", "target", "missed", "hit", "muzzle", "holster"
    ]

    futebol = [
        "soccer", "football", "goal", "ball", "kick", "kicked",
        "field", "goalkeeper", "match", "team", "penalty"
    ]

    contexto = set()

    if sum(1 for p in armas if re.search(rf"\b{re.escape(p)}\b", t)) >= 1:
        contexto.add("armas")

    if sum(1 for p in futebol if re.search(rf"\b{re.escape(p)}\b", t)) >= 2:
        contexto.add("futebol")

    return contexto


def corrigir_coerencia_contextual(original, traduzido):
    """Correção leve pós-tradução baseada no original."""
    if not traduzido:
        return traduzido

    texto = str(traduzido)
    original_l = str(original or "").lower()
    contexto = detectar_contexto_original(original)

    if "armas" in contexto and "futebol" not in contexto:
        if re.search(r"\bshot(s)?\b", original_l) or re.search(r"\bfired\b", original_l):
            texto = re.sub(r"\bchute\b", "tiro", texto, flags=re.I)
            texto = re.sub(r"\bchutes\b", "tiros", texto, flags=re.I)
            texto = re.sub(r"\bpontapé\b", "tiro", texto, flags=re.I)
            texto = re.sub(r"\bpontapés\b", "tiros", texto, flags=re.I)

        if re.search(r"\bmissed\b", original_l):
            texto = re.sub(r"\bsaiu para fora\b", "errou o alvo", texto, flags=re.I)
            texto = re.sub(r"\berrou\b(?! o alvo)", "errou o alvo", texto, flags=re.I)

    correcoes = {
        "deTODOS": "de TODOS",
        "TODOS.Cada": "TODOS. Cada",
        "processo.A": "processo. A",
        "trama.Bruxas": "trama. Bruxas",
        "completaPara": "completa. Para",
        "bemEspero": "bem? Espero",
        "físicaSem": "física. Sem",
        "fisicaSem": "física. Sem",
        "semviolência": "sem violência",
        "semviolencia": "sem violência",
        "lágri mas": "lágrimas",
        "lá gri mas": "lágrimas",
        "gr ito": "grito",
        "TO grito": "O grito",
        "TO gr ito": "O grito",
        "T O grito": "O grito",
        "memó ria": "memória",
        "fí sica": "física",
        "rá pido": "rápido",
        "cére bro": "cérebro",
        "conse guir": "conseguir",
        "sozin has": "sozinhas",
        "emesse": "em esse",
        "nessequarto": "nesse quarto",
    }

    for errado, certo in correcoes.items():
        texto = texto.replace(errado, certo)

    texto = re.sub(r"([a-záàâãéêíóôõúç])([A-ZÁÀÂÃÉÊÍÓÔÕÚÇ][a-záàâãéêíóôõúç]{2,})", r"\1 \2", texto)
    texto = re.sub(r"([.!?;:])([A-ZÁÀÂÃÉÊÍÓÔÕÚÇA-Za-zÀ-ÿ])", r"\1 \2", texto)
    texto = re.sub(r"\s+([,.!?;:])", r"\1", texto)
    texto = re.sub(r"\s{2,}", " ", texto)

    return texto.strip()


# ==================================================
# MEMÓRIA GLOBAL + REVISOR SEGURO DE GÊNERO — VERSÃO 5.4
# ==================================================
# NÃO usa IA externa.
# Foi feito para romance, fantasia, harém reverso e dual/multi POV.
# Ideia principal:
# - aprende personagens automaticamente durante o EPUB;
# - guarda memória temporária do livro inteiro;
# - detecta POV por capítulo;
# - identifica narrador externo/autora;
# - corrige com força apenas primeira pessoa;
# - corrige apelidos por relação/proximidade;
# - usa sistema de confiança para não destruir cenas confusas.

MODO_FANTASIA_SEGURO = True
CONFIANCA_CORRIGIR_NORMAL = 7
CONFIANCA_CORRIGIR_FANTASIA = 10

PARES_GENERO_ADJETIVOS = [
    ("irritado", "irritada"), ("bravo", "brava"), ("zangado", "zangada"),
    ("cansado", "cansada"), ("exausto", "exausta"), ("pronto", "pronta"),
    ("sozinho", "sozinha"), ("preocupado", "preocupada"), ("nervoso", "nervosa"),
    ("animado", "animada"), ("confuso", "confusa"), ("culpado", "culpada"),
    ("ferrado", "ferrada"), ("apaixonado", "apaixonada"), ("ocupado", "ocupada"),
    ("assustado", "assustada"), ("atrasado", "atrasada"), ("chateado", "chateada"),
    ("decepcionado", "decepcionada"), ("envergonhado", "envergonhada"),
    ("orgulhoso", "orgulhosa"), ("obrigado", "obrigada"), ("bonito", "bonita"),
    ("lindo", "linda"), ("doido", "doida"), ("louco", "louca"),
    ("machucado", "machucada"), ("ferido", "ferida"), ("surpreso", "surpresa"),
    ("tenso", "tensa"), ("perdido", "perdida"), ("fodido", "fodida"),
]

FEM_DIALOGO_FORTE = [
    "princesa", "filha", "menina", "garota", "pequena", "querida", "mocinha",
    "minha garota", "minha menina", "minha filha", "jovem senhora", "bebê menina",
    "garotinha", "princesinha", "senhorita",
]

MASC_DIALOGO_FORTE = [
    "príncipe", "filho", "menino", "garoto", "pequeno", "querido", "mocinho",
    "meu garoto", "meu menino", "meu filho", "jovem senhor", "garotinho", "rapazinho",
]

MASC_BLOQUEIO_REAL = [
    "meu pênis", "meu penis", "meu pau", "minha barba", "sou homem", "sou um homem",
    "sou cara", "sou um cara", "o maior cara", "pai solteiro", "marido", "namorado",
    "tio", "rapaz adulto", "meu peito masculino", "cueca boxer",
]

FEM_BLOQUEIO_REAL = [
    "meu sutiã", "meu sutia", "minha calcinha", "estou grávida", "estou gravida",
    "sou mulher", "sou uma mulher", "sou garota", "sou uma garota", "mãe solteira",
    "mae solteira", "esposa", "namorada", "tia", "menstruação", "menstruacao",
]

PALAVRAS_FANTASIA_CONFUSA = [
    "magia", "mágico", "magica", "feiticeiro", "feiticeira", "bruxa", "bruxo", "fada",
    "fae", "vampiro", "vampira", "lobo", "lobisomem", "dragão", "dragao", "demônio",
    "demonio", "deusa", "deus", "alma", "corpo", "troca de corpo", "possessão", "possessao",
    "metamorfo", "shifter", "mate", "vínculo", "vinculo", "harém", "harem", "reverso",
]

RELACOES_FEM_ORIGINAL = [
    r"\bprincess\b", r"\bdaughter\b", r"\bgirl\b", r"\blittle girl\b", r"\bsweet girl\b",
    r"\bmy girl\b", r"\bbaby girl\b", r"\bmommy\b", r"\bmother\b", r"\bwife\b",
    r"\bgirlfriend\b", r"\bsister\b", r"\baunt\b",
]

RELACOES_MASC_ORIGINAL = [
    r"\bprince\b", r"\bson\b", r"\bboy\b", r"\blittle boy\b", r"\bmy boy\b",
    r"\bbaby boy\b", r"\bdaddy\b", r"\bfather\b", r"\bhusband\b", r"\bboyfriend\b",
    r"\bbrother\b", r"\buncle\b",
]

APELIDOS_NEUTROS_ORIGINAL = r"\b(kid|squirt|honey|sweetheart|little one|baby|darling|dear|love)\b"


def criar_memoria_livro():
    return {
        "personagens": {},  # nome -> {M:int, F:int}
        "relacoes": {},  # nome -> lista de relações detectadas
        "historico_livro": "",
        "pov_capitulos": {},
        "ultimo_pov": None,
        "fantasia": False,
        # V5.4: memória REAL do livro inteiro, preenchida antes de traduzir.
        # Ela não reescreve frases. Só ajuda o revisor final a decidir gênero.
        "grupo_masculino_global": False,
        "grupo_feminino_global": False,
        "pov_dominante": None,
        "pre_scan_feito": False,
        "correcoes_genero": 0,
        "correcoes_debug": [],
    }


def _contar_padroes(texto, padroes):
    total = 0
    texto = str(texto or "")
    for p in padroes:
        if re.search(p, texto, flags=re.I):
            total += 1
    return total


def _match_case(novo, antigo):
    if antigo.isupper():
        return novo.upper()
    if antigo[:1].isupper():
        return novo[:1].upper() + novo[1:]
    return novo


def _trocar_palavra(texto, de, para):
    def repl(m):
        return _match_case(para, m.group(0))

    return re.sub(rf"\b{re.escape(de)}\b", repl, texto, flags=re.I)


def _texto_indica_feminino(texto):
    t = str(texto or "").lower()
    return any(p in t for p in FEM_DIALOGO_FORTE)


def _texto_indica_masculino(texto):
    t = str(texto or "").lower()
    return any(p in t for p in MASC_DIALOGO_FORTE)


def _tem_bloqueio_masculino_real(texto):
    t = str(texto or "").lower()
    return any(p in t for p in MASC_BLOQUEIO_REAL)


def _tem_bloqueio_feminino_real(texto):
    t = str(texto or "").lower()
    return any(p in t for p in FEM_BLOQUEIO_REAL)


def detectar_cena_fantasia_ou_confusa(original_all, traduzido_all):
    t = (str(original_all or "") + " " + str(traduzido_all or "")).lower()
    return any(p in t for p in PALAVRAS_FANTASIA_CONFUSA)


def extrair_nomes_provaveis(texto):
    """Extrai nomes próprios prováveis, evitando palavras comuns de início de frase."""
    texto = str(texto or "")
    comuns = {
        "Chapter", "Prologue", "Epilogue", "The", "And", "But", "For", "This", "That", "There",
        "Then", "When", "Where", "What", "Why", "How", "He", "She", "They", "We", "You", "I",
        "His", "Her", "My", "Your", "A", "An", "In", "On", "At", "To", "From", "With",
    }
    nomes = []
    for m in re.finditer(r"\b[A-Z][a-zA-Z'’\-]{2,}\b", texto):
        nome = m.group(0)
        if nome in comuns:
            continue
        if nome.lower() in ["google", "alma", "scriptum"]:
            continue
        nomes.append(nome)
    return nomes[:20]


def reforcar_personagem(memoria_livro, nome, genero, pontos=2, relacao=None):
    if not memoria_livro or not nome or genero not in ["M", "F"]:
        return
    nome = str(nome).strip()
    if len(nome) < 2:
        return
    personagens = memoria_livro.setdefault("personagens", {})
    dados = personagens.setdefault(nome, {"M": 0, "F": 0})
    dados[genero] = min(80, dados.get(genero, 0) + pontos)
    if relacao:
        memoria_livro.setdefault("relacoes", {}).setdefault(nome, [])
        if relacao not in memoria_livro["relacoes"][nome]:
            memoria_livro["relacoes"][nome].append(relacao)


def genero_personagem(memoria_livro, nome):
    if not memoria_livro or not nome:
        return None, 0
    dados = memoria_livro.get("personagens", {}).get(nome)
    if not dados:
        return None, 0
    m = dados.get("M", 0)
    f = dados.get("F", 0)
    if f >= m + 3 and f >= 4:
        return "F", f
    if m >= f + 3 and m >= 4:
        return "M", m
    return None, max(m, f)


def aprender_personagens_do_trecho(original, traduzido, memoria_livro):
    if not memoria_livro:
        return
    original = str(original or "")
    traduzido = str(traduzido or "")
    junto_l = (original + " " + traduzido).lower()
    nomes = extrair_nomes_provaveis(original)

    # Se uma frase tem nome + she/her/princess/daughter/girl, reforça feminino.
    # Se tem nome + he/him/prince/son/boy, reforça masculino.
    for nome in nomes:
        pad_nome = re.escape(nome)
        janela_nome = re.search(rf"\b{pad_nome}\b(.{{0,120}})", original, flags=re.I | re.S)
        janela = janela_nome.group(0).lower() if janela_nome else original.lower()

        if re.search(r"\b(she|her|hers|princess|daughter|girl|mommy|mother|wife|girlfriend|sister)\b", janela):
            reforcar_personagem(memoria_livro, nome, "F", 3, "pista feminina")
        if re.search(r"\b(he|him|his|prince|son|boy|daddy|father|husband|boyfriend|brother)\b", janela):
            reforcar_personagem(memoria_livro, nome, "M", 3, "pista masculina")

    # Reforça com relações sem nome específico no histórico do livro.
    if any(re.search(p, original, flags=re.I) for p in RELACOES_FEM_ORIGINAL) or _texto_indica_feminino(traduzido):
        memoria_livro["historico_livro"] = (memoria_livro.get("historico_livro", "") + " FEM_REL " + traduzido)[-50000:]
    if any(re.search(p, original, flags=re.I) for p in RELACOES_MASC_ORIGINAL) or _texto_indica_masculino(traduzido):
        memoria_livro["historico_livro"] = (memoria_livro.get("historico_livro", "") + " MASC_REL " + traduzido)[
            -50000:]

    if detectar_cena_fantasia_ou_confusa(original, traduzido):
        memoria_livro["fantasia"] = True


def _pontuar_genero_pov(original, traduzido):
    original_l = str(original or "").lower()
    traduzido_l = str(traduzido or "").lower()

    score_m = 0
    score_f = 0

    pistas_m_original = [
        r"\bmy\s+(?:dick|cock|penis)\b", r"\bboxer\s+briefs?\b",
        r"\bi'?m\s+(?:a\s+)?(?:man|guy|boy|father|dad|husband|boyfriend|uncle)\b",
        r"\bsingle\s+dad\b", r"\bmy\s+best\s+friend\b.{0,120}\b(?:he|him|his)\b",
    ]
    pistas_f_original = [
        r"\bmy\s+(?:bra|pussy|period)\b", r"\bi'?m\s+(?:a\s+)?(?:woman|girl|mother|mom|wife|girlfriend|aunt)\b",
        r"\bpregnan(?:t|cy)\b", r"\bsingle\s+mom\b", r"\bmy\s+best\s+friend\b.{0,120}\b(?:she|her|hers)\b",
    ]
    pistas_m_pt = [
        r"\bmeu\s+p[eê]nis\b", r"\bmeu\s+pau\b", r"\bcueca\s+boxer\b",
        r"\bsou\s+(?:um\s+)?(?:homem|cara|pai|marido|namorado|tio)\b", r"\bo\s+maior\s+cara\b",
        r"\bpai\s+solteiro\b", r"\bmeu\s+melhor\s+amigo\b",
    ]
    pistas_f_pt = [
        r"\bmeu\s+suti[ãa]\b", r"\bminha\s+calcinha\b", r"\bestou\s+gr[aá]vida\b",
        r"\bsou\s+(?:uma\s+)?(?:mulher|garota|mãe|mae|esposa|namorada|tia)\b",
        r"\bmãe\s+solteira\b", r"\bminha\s+melhor\s+amiga\b",
    ]

    score_m += 6 * _contar_padroes(original_l, pistas_m_original)
    score_f += 6 * _contar_padroes(original_l, pistas_f_original)
    score_m += 6 * _contar_padroes(traduzido_l, pistas_m_pt)
    score_f += 6 * _contar_padroes(traduzido_l, pistas_f_pt)

    # Pistas de diálogo contam pouco porque podem ser outro personagem.
    score_f += sum(1 for p in FEM_DIALOGO_FORTE if p in traduzido_l)
    score_m += sum(1 for p in MASC_DIALOGO_FORTE if p in traduzido_l)

    return score_m, score_f


def detectar_narrador_externo(originais, traduzidas):
    """Detecta terceira pessoa/narrador externo para evitar forçar gênero do 'eu'."""
    texto = (" ".join(str(x or "") for x in originais) + " " + " ".join(str(x or "") for x in traduzidas)).lower()
    primeira = len(re.findall(r"\b(i|i'm|i’ve|i'll|my|me|eu|meu|minha|estou|sou|fiquei|vou)\b", texto, flags=re.I))
    terceira = len(re.findall(r"\b(she|her|he|him|his|ela|ele|dela|dele|sua|seu)\b", texto, flags=re.I))
    dialogos = texto.count('"') + texto.count('“') + texto.count('”')
    if terceira >= primeira * 3 + 8 and primeira <= 8:
        return True
    if terceira >= 25 and primeira <= 4 and dialogos < 12:
        return True
    return False


def detectar_pov_global_capitulo(originais, traduzidas, memoria_livro=None, capitulo=""):
    original_all = " ".join(str(x or "") for x in originais).lower()
    traducao_all = " ".join(str(x or "") for x in traduzidas).lower()

    if detectar_narrador_externo(originais, traduzidas):
        return "EXTERNO", 0

    score_m, score_f = _pontuar_genero_pov(original_all, traducao_all)

    # Nomes de capítulo às vezes são o nome do POV. Se já aprendemos o personagem, usa como pista.
    if memoria_livro and capitulo:
        for nome in extrair_nomes_provaveis(capitulo):
            g, conf = genero_personagem(memoria_livro, nome)
            if g == "M":
                score_m += min(10, conf)
            elif g == "F":
                score_f += min(10, conf)

    # Detecta capítulos por título tipo "MAV", "DALLAS" quando já existe memória.
    if memoria_livro:
        nomes_no_texto = extrair_nomes_provaveis(capitulo or "")
        for nome in nomes_no_texto:
            g, conf = genero_personagem(memoria_livro, nome)
            if g == "M": score_m += conf
            if g == "F": score_f += conf

    if score_m >= score_f + 4 and score_m >= 6:
        return "M", score_m
    if score_f >= score_m + 4 and score_f >= 6:
        return "F", score_f
    return None, max(score_m, score_f)


def detectar_genero_pov_seguro(original, traduzido, memoria=None):
    score_m, score_f = _pontuar_genero_pov(original, traduzido)
    if memoria:
        score_m += memoria.get("pov_m", 0)
        score_f += memoria.get("pov_f", 0)
    if score_m >= score_f + 3 and score_m >= 4:
        return "M"
    if score_f >= score_m + 3 and score_f >= 4:
        return "F"
    return None


def _corrigir_em_janela_primeira_pessoa(texto, alvo, substituto, janela_chars=140):
    padrao = re.compile(rf"\b{re.escape(alvo)}\b", flags=re.I)
    partes = []
    ultimo = 0
    marcadores = re.compile(
        r"(?:\beu\b|\bme\b|\bmeu\b|\bminha\b|\bestou\b|\btô\b|\bto\b|\bfiquei\b|\bfico\b|"
        r"\bsou\b|\bestava\b|\btava\b|\bcontinuo\b|\bme\s+sinto\b|\bsinto-me\b|"
        r"\bme\s+sentia\b|\bme\s+vi\b|\bvou\s+ficar\b|\bposso\s+ficar\b|"
        r"\bdevo\s+ficar\b|\bcomecei\s+a\s+ficar\b|\bestou\s+ficando\b)",
        flags=re.I,
    )
    for m in padrao.finditer(texto):
        inicio = max(0, m.start() - janela_chars)
        janela = texto[inicio:m.start()]
        # Não atravessa muita pontuação: reduz risco em diálogos misturados.
        if len(re.findall(r"[.!?]", janela)) > 1:
            continue
        if marcadores.search(janela):
            partes.append(texto[ultimo:m.start()])
            partes.append(_match_case(substituto, m.group(0)))
            ultimo = m.end()
    partes.append(texto[ultimo:])
    return "".join(partes)


def corrigir_genero_primeira_pessoa(texto, genero_pov):
    if not texto or genero_pov not in ["M", "F"]:
        return texto
    novo = str(texto)
    for masc, fem in PARES_GENERO_ADJETIVOS:
        if genero_pov == "M":
            novo = _corrigir_em_janela_primeira_pessoa(novo, fem, masc, 150)
        else:
            novo = _corrigir_em_janela_primeira_pessoa(novo, masc, fem, 150)
    return novo


def corrigir_genero_primeira_pessoa_forte(texto, genero_pov, confianca=0, fantasia=False):
    if not texto or genero_pov not in ["M", "F"]:
        return texto
    limite = CONFIANCA_CORRIGIR_FANTASIA if fantasia else CONFIANCA_CORRIGIR_NORMAL
    if confianca < limite:
        return corrigir_genero_primeira_pessoa(texto, genero_pov)
    novo = str(texto)
    for masc, fem in PARES_GENERO_ADJETIVOS:
        if genero_pov == "M":
            novo = _corrigir_em_janela_primeira_pessoa(novo, fem, masc, 220)
        else:
            novo = _corrigir_em_janela_primeira_pessoa(novo, masc, fem, 220)
    return novo


def _tem_marcador_primeira_pessoa(texto):
    t = str(texto or "")
    return re.search(
        r"\b(eu|me|meu|minha|comigo|estou|tô|to|fiquei|fico|sou|estava|tava|vou\s+ficar|me\s+sinto|sinto-me)\b",
        t,
        flags=re.I,
    ) is not None


def _corrigir_concordancia_local_segura(texto):
    """
    Corrige erros gramaticais óbvios sem tentar adivinhar contexto.
    Útil para casos de harém reverso em que a revisão puxou feminino demais:
    - outro garota -> outro garoto
    - o garota -> o garoto
    - uma garoto -> uma garota
    """
    if not texto:
        return texto

    novo = str(texto)

    trocas_regex = [
        (r"\b(o|um|outro|esse|este|aquele|mesmo)\s+garota\b", r"\1 garoto"),
        (r"\b(o|um|outro|esse|este|aquele|mesmo)\s+menina\b", r"\1 menino"),
        (r"\b(o|um|outro|esse|este|aquele|mesmo)\s+pequena\b", r"\1 pequeno"),
        (r"\b(o|um|outro|esse|este|aquele|mesmo)\s+querida\b", r"\1 querido"),
        (r"\b(a|uma|outra|essa|esta|aquela|mesma)\s+garoto\b", r"\1 garota"),
        (r"\b(a|uma|outra|essa|esta|aquela|mesma)\s+menino\b", r"\1 menina"),
        (r"\b(a|uma|outra|essa|esta|aquela|mesma)\s+pequeno\b", r"\1 pequena"),
        (r"\b(a|uma|outra|essa|esta|aquela|mesma)\s+querido\b", r"\1 querida"),
    ]

    for padrao, repl in trocas_regex:
        novo = re.sub(padrao, repl, novo, flags=re.I)

    return novo


def _grupo_masculino_recente(memoria):
    hist = str((memoria or {}).get("historico", "") or "").lower()[-6000:]
    if not hist:
        return False

    pistas_m = [
        "garotos", "homens", "caras", "rapazes", "meninos", "meus garotos",
        "tyler", "josh", "ethan", "hud", "hayes", "dallas", "charlie",
    ]
    pistas_f = ["garotas", "mulheres", "meninas", "amigas", "minhas garotas", "minhas amigas"]

    score_m = sum(hist.count(p) for p in pistas_m)
    score_f = sum(hist.count(p) for p in pistas_f)

    # Dois nomes masculinos ou palavra de grupo masculina recente já é pista boa.
    nomes_m = len(set(re.findall(r"\b(tyler|josh|ethan|hud|hayes|dallas|charlie)\b", hist)))
    if nomes_m >= 2:
        score_m += 3

    return score_m >= score_f + 2 and score_m >= 2


def _corrigir_plural_grupo_seguro(original, texto, memoria):
    """
    Corrige 'elas' para 'eles' quando o contexto recente é claramente grupo masculino/misto.
    Não mexe se houver pista feminina forte na própria frase.
    """
    if not texto:
        return texto

    novo = str(texto)
    frase_l = novo.lower()
    original_l = str(original or "").lower()

    # Só mexe quando o original é plural neutro/masculino em inglês ou quando há grupo masculino recente.
    original_plural = re.search(r"\b(they|them|their|boys|guys|men)\b", original_l, flags=re.I)
    grupo_m = _grupo_masculino_recente(memoria)

    if not (grupo_m or original_plural):
        return novo

    # Não mexe se a frase fala explicitamente de mulheres/amigas/garotas.
    if re.search(r"\b(amigas|mulheres|garotas|meninas|minhas garotas|minhas amigas)\b", frase_l, flags=re.I):
        return novo

    novo = re.sub(r"\bElas\s+confiam\b", "Eles confiam", novo, flags=re.I)
    novo = re.sub(r"\belas\s+confiam\b", "eles confiam", novo, flags=re.I)
    novo = re.sub(r"\bElas\s+podiam\b", "Eles podiam", novo, flags=re.I)
    novo = re.sub(r"\belas\s+podiam\b", "eles podiam", novo, flags=re.I)
    novo = re.sub(r"\bElas\s+fizeram\b", "Eles fizeram", novo, flags=re.I)
    novo = re.sub(r"\belas\s+fizeram\b", "eles fizeram", novo, flags=re.I)

    return novo


def _corrigir_primo_prima_seguro(original, texto, memoria):
    """
    Não tenta adivinhar todo cousin/primo/prima.
    Só corrige o caso mais comum em harém reverso: 'a prima dele' quando o histórico aponta
    para grupo masculino e não há mulher explícita na frase.
    """
    if not texto:
        return texto

    novo = str(texto)
    original_l = str(original or "").lower()
    frase_l = novo.lower()

    if not re.search(r"\b(cousin|male cousin|his cousin)\b", original_l, flags=re.I) and "prima dele" not in frase_l:
        return novo

    if re.search(r"\b(ela|dela|mulher|garota|menina|female cousin)\b", original_l, flags=re.I):
        return novo

    if _grupo_masculino_recente(memoria) or re.search(r"\b(his cousin|male cousin)\b", original_l, flags=re.I):
        novo = re.sub(r"\ba\s+prima\s+dele\b", "o primo dele", novo, flags=re.I)
        novo = re.sub(r"\bprima\s+dele\b", "primo dele", novo, flags=re.I)

    return novo


def corrigir_genero_por_memoria_dialogo(original, texto, memoria, memoria_livro=None):
    if not texto:
        return texto

    memoria = memoria or {}
    novo = str(texto)
    original_l = str(original or "").lower()
    hist = memoria.get("historico", "")
    hist_longo = (hist + " " + novo)[-9000:].lower()
    hist_curto = (hist + " " + novo)[-2500:].lower()

    # V5: em fantasia/harém reverso, a memória de diálogo NÃO pode feminizar todo mundo.
    # Ela serve principalmente para apelidos neutros do original (kid, squirt, baby etc.).
    if _texto_indica_feminino(hist_longo) and not _tem_bloqueio_masculino_real(hist_curto):
        memoria["alvo_dialogo"] = "F"
        memoria["forca_alvo"] = min(18, memoria.get("forca_alvo", 0) + 2)
    elif _texto_indica_masculino(hist_longo) and not _tem_bloqueio_feminino_real(hist_curto):
        if not any(p in hist_curto for p in ["princesa", "filha", "menina", "garota", "pequena"]):
            memoria["alvo_dialogo"] = "M"
            memoria["forca_alvo"] = min(18, memoria.get("forca_alvo", 0) + 2)

    alvo = memoria.get("alvo_dialogo")
    forca = memoria.get("forca_alvo", 0)
    fantasia = bool(memoria.get("fantasia") or (memoria_livro or {}).get("fantasia"))
    limite = 11 if fantasia else 6

    original_tem_apelido_neutro = re.search(APELIDOS_NEUTROS_ORIGINAL, original_l, flags=re.I)
    original_tem_feminino = any(re.search(p, original_l, flags=re.I) for p in RELACOES_FEM_ORIGINAL)
    original_tem_masculino = any(re.search(p, original_l, flags=re.I) for p in RELACOES_MASC_ORIGINAL)

    # Se o original aponta para nome conhecido no livro, usa o gênero aprendido com cuidado.
    genero_nome = None
    conf_nome = 0
    if memoria_livro:
        for nome in extrair_nomes_provaveis(original):
            g, conf = genero_personagem(memoria_livro, nome)
            if conf > conf_nome:
                genero_nome, conf_nome = g, conf

    if genero_nome and conf_nome >= 10:
        alvo = genero_nome
        forca = max(forca, min(14, conf_nome))

    # V5: só corrige garoto/garota por diálogo se houver apelido/relação no ORIGINAL.
    # Isso impede 'outro garoto' virar 'outro garota' só porque o POV é feminino.
    if alvo == "F" and forca >= limite and (original_tem_apelido_neutro or original_tem_feminino):
        if not _tem_bloqueio_masculino_real(novo):
            novo = _trocar_palavra(novo, "garoto", "garota")
            novo = _trocar_palavra(novo, "pequeno", "pequena")
            novo = _trocar_palavra(novo, "querido", "querida")
    elif alvo == "M" and forca >= limite and (original_tem_apelido_neutro or original_tem_masculino):
        if not _tem_bloqueio_feminino_real(novo):
            novo = _trocar_palavra(novo, "garota", "garoto")
            novo = _trocar_palavra(novo, "pequena", "pequeno")
            novo = _trocar_palavra(novo, "querida", "querido")

    # Correções locais seguras para problemas de concordância e grupo.
    novo = _corrigir_concordancia_local_segura(novo)
    novo = _corrigir_plural_grupo_seguro(original, novo, memoria)
    novo = _corrigir_primo_prima_seguro(original, novo, memoria)

    if _texto_indica_feminino(novo) and (original_tem_apelido_neutro or original_tem_feminino):
        memoria["alvo_dialogo"] = "F"
        memoria["forca_alvo"] = min(18, memoria.get("forca_alvo", 0) + 1)
    elif _texto_indica_masculino(novo) and (original_tem_apelido_neutro or original_tem_masculino):
        memoria["alvo_dialogo"] = "M"
        memoria["forca_alvo"] = min(18, memoria.get("forca_alvo", 0) + 1)

    memoria["historico"] = (hist + " " + novo)[-14000:]
    memoria["forca_alvo"] = max(0, memoria.get("forca_alvo", 0) - 1)
    return novo


def corrigir_dialogo_feminino_forte(original, texto, memoria, memoria_livro=None):
    if not texto:
        return texto

    novo = str(texto)
    original_l = str(original or "").lower()
    hist = str(memoria.get("historico", "") or "").lower()

    feminino_recente = any(p in hist[-3500:] for p in [
        "princesa", "filha", "menina", "minha filha", "senhorita"
    ])

    masculino_real_agora = _tem_bloqueio_masculino_real(novo)
    apelido_neutro_original = re.search(APELIDOS_NEUTROS_ORIGINAL, original_l, flags=re.I)
    relacao_fem_original = any(re.search(p, original_l, flags=re.I) for p in RELACOES_FEM_ORIGINAL)

    # V5: removido o gatilho 'fem_rel do livro inteiro', porque ele prejudicava harém reverso.
    # Agora só corrige quando a frase ORIGINAL tem apelido neutro/relação feminina e o contexto recente confirma.
    if feminino_recente and not masculino_real_agora and (apelido_neutro_original or relacao_fem_original):
        novo = _trocar_palavra(novo, "garoto", "garota")
        novo = _trocar_palavra(novo, "pequeno", "pequena")
        novo = _trocar_palavra(novo, "querido", "querida")

    novo = _corrigir_concordancia_local_segura(novo)
    novo = _corrigir_plural_grupo_seguro(original, novo, memoria)
    novo = _corrigir_primo_prima_seguro(original, novo, memoria)
    return novo


# ==================================================
# REVISOR CIRÚRGICO DE GÊNERO E SENTIDO — V5.4
# ==================================================
# Regra principal: NÃO reescreve frase inteira.
# Só corrige palavras pontuais quando o ORIGINAL dá pista forte.

def _tem_original_masculino_forte(original):
    o = str(original or "").lower()
    return re.search(
        r"\b(boy|boys|guy|guys|man|men|male|him|his|he|boyfriend|husband|brother|uncle|son|prince)\b",
        o,
        flags=re.I,
    ) is not None


def _tem_original_feminino_forte(original):
    o = str(original or "").lower()
    return re.search(
        r"\b(girl|girls|woman|women|female|her|hers|she|girlfriend|wife|sister|aunt|daughter|princess)\b",
        o,
        flags=re.I,
    ) is not None


def _original_tem_grupo_masculino(original):
    o = str(original or "").lower()
    return re.search(r"\b(boys|guys|men|brothers|the guys|the boys|they|them|their)\b", o,
                     flags=re.I) is not None and not re.search(r"\b(girls|women|sisters|the girls)\b", o, flags=re.I)


def _original_tem_trust(original):
    o = str(original or "").lower()
    return re.search(r"\b(trust|trusts|trusted|trusting|confide|confided|believe|believed)\b", o,
                     flags=re.I) is not None


def _corrigir_meus_garotos(original, texto):
    if not texto:
        return texto
    novo = str(texto)
    o = str(original or "").lower()
    # Só troca quando o original fala em my boys / our boys / the boys.
    if re.search(r"\b(my|our|the)\s+boys\b", o, flags=re.I):
        novo = re.sub(r"\bmeus\s+filhos\b", "meus garotos", novo, flags=re.I)
        novo = re.sub(r"\bnossos\s+filhos\b", "nossos garotos", novo, flags=re.I)
        novo = re.sub(r"\bos\s+filhos\b", "os garotos", novo, flags=re.I)
    return novo


def _corrigir_trust_sem_mudar_sentido(original, texto):
    if not texto:
        return texto
    novo = str(texto)
    if not _original_tem_trust(original):
        return novo

    # Quando o Google troca trust por investir/apostar, devolve para confiar.
    trocas = [
        (r"\bElas\s+investiram\s+em\s+mim\b", "Eles confiaram em mim"),
        (r"\belas\s+investiram\s+em\s+mim\b", "eles confiaram em mim"),
        (r"\bEles\s+investiram\s+em\s+mim\b", "Eles confiaram em mim"),
        (r"\beles\s+investiram\s+em\s+mim\b", "eles confiaram em mim"),
        (r"\bElas\s+apostaram\s+em\s+mim\b", "Eles confiaram em mim"),
        (r"\belas\s+apostaram\s+em\s+mim\b", "eles confiaram em mim"),
        (r"\bEles\s+apostaram\s+em\s+mim\b", "Eles confiaram em mim"),
        (r"\beles\s+apostaram\s+em\s+mim\b", "eles confiaram em mim"),
    ]
    for padrao, repl in trocas:
        novo = re.sub(padrao, repl, novo, flags=re.I)

    # Se ainda ficou Elas confiam em mim e o original é they/trust, puxa para masculino/misto.
    if re.search(r"\b(they|them|their)\b", str(original or ""), flags=re.I):
        novo = re.sub(r"\bElas\s+confiam\s+em\s+mim\b", "Eles confiam em mim", novo, flags=re.I)
        novo = re.sub(r"\belas\s+confiam\s+em\s+mim\b", "eles confiam em mim", novo, flags=re.I)
        novo = re.sub(r"\bElas\s+confiaram\s+em\s+mim\b", "Eles confiaram em mim", novo, flags=re.I)
        novo = re.sub(r"\belas\s+confiaram\s+em\s+mim\b", "eles confiaram em mim", novo, flags=re.I)

    return novo


def _corrigir_boy_girl_por_original(original, texto):
    if not texto:
        return texto
    novo = str(texto)
    o = str(original or "").lower()

    # Se o original tem boy/boys/guy/guys e NÃO tem girl/girls, corrige garota/garotas para garoto/garotos.
    if re.search(r"\b(boy|boys|guy|guys)\b", o, flags=re.I) and not re.search(r"\b(girl|girls)\b", o, flags=re.I):
        novo = re.sub(r"\b(a|uma|outra|essa|esta|aquela)\s+garota\b", lambda m: ("o" if m.group(
            1).lower() == "a" else "um" if m.group(1).lower() == "uma" else "outro" if m.group(
            1).lower() == "outra" else "esse" if m.group(1).lower() == "essa" else "este" if m.group(
            1).lower() == "esta" else "aquele") + " garoto", novo, flags=re.I)
        novo = re.sub(r"\bgarota\b", "garoto", novo, flags=re.I)
        novo = re.sub(r"\bgarotas\b", "garotos", novo, flags=re.I)

    # O contrário também, mas só com original feminino forte.
    if re.search(r"\b(girl|girls)\b", o, flags=re.I) and not re.search(r"\b(boy|boys|guy|guys)\b", o, flags=re.I):
        novo = re.sub(r"\b(o|um|outro|esse|este|aquele)\s+garoto\b", lambda m: ("a" if m.group(
            1).lower() == "o" else "uma" if m.group(1).lower() == "um" else "outra" if m.group(
            1).lower() == "outro" else "essa" if m.group(1).lower() == "esse" else "esta" if m.group(
            1).lower() == "este" else "aquela") + " garota", novo, flags=re.I)
    return novo


def _corrigir_primo_por_original_e_frase(original, texto, memoria=None):
    if not texto:
        return texto
    novo = str(texto)
    o = str(original or "").lower()
    n = novo.lower()

    # Se original fala his cousin/male cousin, é masculino.
    if re.search(r"\b(his\s+cousin|male\s+cousin)\b", o, flags=re.I):
        novo = re.sub(r"\ba\s+prima\s+dele\b", "o primo dele", novo, flags=re.I)
        novo = re.sub(r"\bprima\s+dele\b", "primo dele", novo, flags=re.I)

    # Se a frase já tem 'meu tio' e 'prima dele', no seu padrão de livro isso costuma ser primo homem.
    if "prima dele" in n and re.search(r"\b(meu\s+tio|tio\s+tamb[eé]m|uncle)\b", n + " " + o, flags=re.I):
        novo = re.sub(r"\ba\s+prima\s+dele\b", "o primo dele", novo, flags=re.I)
        novo = re.sub(r"\bprima\s+dele\b", "primo dele", novo, flags=re.I)

    return novo


def _corrigir_ele_ela_grupo(original, texto, memoria=None):
    if not texto:
        return texto
    novo = str(texto)
    o = str(original or "").lower()
    n = novo.lower()

    if _original_tem_grupo_masculino(original) or _grupo_masculino_recente(memoria or {}):
        if not re.search(r"\b(amigas|mulheres|garotas|meninas|minhas garotas|minhas amigas)\b", n, flags=re.I):
            pares = [
                (r"\bElas\s+confiam\b", "Eles confiam"),
                (r"\belas\s+confiam\b", "eles confiam"),
                (r"\bElas\s+confiaram\b", "Eles confiaram"),
                (r"\belas\s+confiaram\b", "eles confiaram"),
                (r"\bElas\s+podiam\b", "Eles podiam"),
                (r"\belas\s+podiam\b", "eles podiam"),
                (r"\bElas\s+poderiam\b", "Eles poderiam"),
                (r"\belas\s+poderiam\b", "eles poderiam"),
                (r"\bElas\s+fizeram\b", "Eles fizeram"),
                (r"\belas\s+fizeram\b", "eles fizeram"),
                (r"\bElas\s+disseram\b", "Eles disseram"),
                (r"\belas\s+disseram\b", "eles disseram"),
                (r"\bElas\s+queriam\b", "Eles queriam"),
                (r"\belas\s+queriam\b", "eles queriam"),
            ]
            for padrao, repl in pares:
                novo = re.sub(padrao, repl, novo, flags=re.I)
    return novo


def _corrigir_adjetivo_fala_masculina(original, texto, memoria=None):
    if not texto:
        return texto
    novo = str(texto)
    contexto = (str(original or "") + " " + novo + " " + str((memoria or {}).get("historico", ""))[-1200:]).lower()
    tem_masc = re.search(r"\b(tyler|josh|ethan|hayes|hud|dallas|charlie|ele|dele|homem|garoto|cara|boy|he|him|his)\b",
                         contexto, flags=re.I)
    tem_fem_forte = re.search(r"\b(evie|eva|ela|dela|mulher|garota|girl|she|her)\b", contexto, flags=re.I)

    # Correções pontuais de fala. Só quando há forte masculino e não há frase explicitamente feminina.
    if tem_masc:
        # Fique calmo/calma geralmente é ordem para a pessoa alvo. Se há homem no contexto, puxa para calmo.
        novo = re.sub(r"\bFique\s+calma\b", "Fique calmo", novo, flags=re.I)
        novo = re.sub(r"\bfique\s+calma\b", "fique calmo", novo, flags=re.I)

        # Pergunta direta para homem: Por que você está toda arrumada?
        novo = re.sub(r"\bPor\s+que\s+você\s+está\s+toda\s+arrumada\b", "Por que você está todo arrumado", novo,
                      flags=re.I)
        novo = re.sub(r"\bpor\s+que\s+você\s+está\s+toda\s+arrumada\b", "por que você está todo arrumado", novo,
                      flags=re.I)
    return novo


def _corrigir_convencer_lo_la(original, texto):
    if not texto:
        return texto
    novo = str(texto)
    o = str(original or "").lower()

    # Limpa forma quebrada convencê-lo(a), usando original quando possível.
    if re.search(r"\bher\b", o, flags=re.I) and not re.search(r"\bhim\b", o, flags=re.I):
        novo = re.sub(r"\bconvencê-lo\(a\)\b", "convencê-la", novo, flags=re.I)
        novo = re.sub(r"\bconvencê-lo\b", "convencê-la", novo, flags=re.I)
    elif re.search(r"\bhim\b", o, flags=re.I) and not re.search(r"\bher\b", o, flags=re.I):
        novo = re.sub(r"\bconvencê-lo\(a\)\b", "convencê-lo", novo, flags=re.I)
        novo = re.sub(r"\bconvencê-la\b", "convencê-lo", novo, flags=re.I)
    else:
        # Se a frase fala de exame/médico e tem contexto de narradora/feminino, geralmente é convencê-la.
        if re.search(r"\b(exame\s+m[eé]dico|m[eé]dico|doctor|exam)\b", (o + " " + novo).lower(), flags=re.I):
            novo = re.sub(r"\bconvencê-lo\(a\)\b", "convencê-la", novo, flags=re.I)

    return novo


def _corrigir_ordem_frase_investigar(texto):
    if not texto:
        return texto
    novo = str(texto)
    # Corrige especificamente o defeito gerado pelo Google sem reescrever o parágrafo.
    novo = re.sub(
        r"\bPor\s+mais\s+tentador\s+que\s+investigar\s+fosse\s+(?:porque|por\s+que)\b",
        "Por mais tentador que fosse investigar por que",
        novo,
        flags=re.I,
    )
    novo = re.sub(
        r"\bO\s+mais\s+tentador\s+que\s+investigar\s+fosse\s+(?:porque|por\s+que)\b",
        "Por mais tentador que fosse investigar por que",
        novo,
        flags=re.I,
    )
    return novo


def _corrigir_genero_com_memoria_global(original, texto, memoria=None, memoria_livro=None):
    """Correções finais usando a memória do livro inteiro. Só troca termos pontuais."""
    if not texto:
        return texto
    novo = str(texto)
    antes_geral = novo
    o = str(original or "").lower()
    n = novo.lower()
    memoria = memoria or {}
    memoria_livro = memoria_livro or {}

    grupo_masc = bool(memoria_livro.get("grupo_masculino_global")) or _grupo_masculino_recente(memoria)
    original_masc = _tem_original_masculino_forte(original) or re.search(r"\b(boy|boys|guy|guys|he|him|his|men)\b", o,
                                                                         flags=re.I)
    original_fem = _tem_original_feminino_forte(original) or re.search(r"\b(girl|girls|she|her|hers|women)\b", o,
                                                                       flags=re.I)

    # 1) Caso marcado: "a garota que me beijou" quando original é masculino ou memória global aponta grupo masculino.
    if (original_masc and not original_fem) or (
            grupo_masc and re.search(r"\b(beijou|abraço|abraco|garota que me|outra garota)\b", n, flags=re.I)):
        antes = novo
        novo = re.sub(r"\ba\s+garota\s+que\s+me\s+beijou\b", "o garoto que me beijou", novo, flags=re.I)
        novo = re.sub(r"\boutra\s+garota\s+que\s+tamb[eé]m\s+me\s+beijou\b", "outro garoto que também me beijou", novo,
                      flags=re.I)
        novo = re.sub(r"\boutra\s+garota\b", "outro garoto", novo, flags=re.I)
        if original_masc and not original_fem:
            novo = re.sub(r"\bgarota\b", "garoto", novo, flags=re.I)
            novo = re.sub(r"\bgarotas\b", "garotos", novo, flags=re.I)
        _registrar_correcao(memoria_livro, antes, novo, "garota->garoto por original/memória global")

    # 2) Caso marcado: elas confiam/investiram em mim. Se tem trust no original OU grupo masculino + segredo, corrige.
    if _original_tem_trust(original) or (
            grupo_masc and re.search(r"\b(segredo|segredos|confi|investiram em mim|guerra de travesseiros)\b", n,
                                     flags=re.I)):
        antes = novo
        novo = re.sub(r"\bElas\s+investiram\s+em\s+mim\b", "Eles confiaram em mim", novo, flags=re.I)
        novo = re.sub(r"\belas\s+investiram\s+em\s+mim\b", "eles confiaram em mim", novo, flags=re.I)
        novo = re.sub(r"\bElas\s+apostaram\s+em\s+mim\b", "Eles confiaram em mim", novo, flags=re.I)
        novo = re.sub(r"\belas\s+apostaram\s+em\s+mim\b", "eles confiaram em mim", novo, flags=re.I)
        novo = re.sub(r"\bElas\s+confiam\s+em\s+mim\b", "Eles confiam em mim", novo, flags=re.I)
        novo = re.sub(r"\belas\s+confiam\s+em\s+mim\b", "eles confiam em mim", novo, flags=re.I)
        novo = re.sub(r"\bElas\s+confiaram\s+em\s+mim\b", "Eles confiaram em mim", novo, flags=re.I)
        novo = re.sub(r"\belas\s+confiaram\s+em\s+mim\b", "eles confiaram em mim", novo, flags=re.I)
        _registrar_correcao(memoria_livro, antes, novo, "elas/investiram->eles/confiaram")

    # 3) Grupo masculino global: não deixa plural feminino quando a frase não fala claramente de mulheres.
    if grupo_masc and not re.search(r"\b(amigas|mulheres|meninas|minhas\s+garotas|minhas\s+amigas)\b", n, flags=re.I):
        antes = novo
        pares = [
            (r"\bElas\s+podiam\b", "Eles podiam"),
            (r"\belas\s+podiam\b", "eles podiam"),
            (r"\bElas\s+poderiam\b", "Eles poderiam"),
            (r"\belas\s+poderiam\b", "eles poderiam"),
            (r"\bElas\s+fizeram\b", "Eles fizeram"),
            (r"\belas\s+fizeram\b", "eles fizeram"),
            (r"\bElas\s+queriam\b", "Eles queriam"),
            (r"\belas\s+queriam\b", "eles queriam"),
        ]
        for padrao, repl in pares:
            novo = re.sub(padrao, repl, novo, flags=re.I)
        _registrar_correcao(memoria_livro, antes, novo, "plural feminino->masculino por grupo global")

    # 4) Relações masculinas/femininas pelo original.
    if re.search(r"\b(his\s+cousin|male\s+cousin)\b", o, flags=re.I) or (grupo_masc and "prima dele" in n):
        antes = novo
        novo = re.sub(r"\ba\s+prima\s+dele\b", "o primo dele", novo, flags=re.I)
        novo = re.sub(r"\bprima\s+dele\b", "primo dele", novo, flags=re.I)
        _registrar_correcao(memoria_livro, antes, novo, "prima->primo por relação/memória")

    # 5) My boys / the boys.
    if re.search(r"\b(my|our|the)\s+boys\b", o, flags=re.I):
        antes = novo
        novo = re.sub(r"\bmeus\s+filhos\b", "meus garotos", novo, flags=re.I)
        novo = re.sub(r"\bnossos\s+filhos\b", "nossos garotos", novo, flags=re.I)
        novo = re.sub(r"\bos\s+filhos\b", "os garotos", novo, flags=re.I)
        _registrar_correcao(memoria_livro, antes, novo, "my boys->meus garotos")

    return novo


def corrigir_genero_sentido_cirurgico(original, texto, memoria=None, memoria_livro=None):
    """
    Camada final. Só corrige termos pontuais.
    Não reorganiza a tradução inteira.
    """
    if not texto:
        return texto
    novo = str(texto)

    novo = _corrigir_ordem_frase_investigar(novo)
    novo = _corrigir_meus_garotos(original, novo)
    novo = _corrigir_trust_sem_mudar_sentido(original, novo)
    novo = _corrigir_boy_girl_por_original(original, novo)
    novo = _corrigir_ele_ela_grupo(original, novo, memoria)
    novo = _corrigir_primo_por_original_e_frase(original, novo, memoria)
    novo = _corrigir_adjetivo_fala_masculina(original, novo, memoria)
    novo = _corrigir_convencer_lo_la(original, novo)
    novo = _corrigir_genero_com_memoria_global(original, novo, memoria, memoria_livro)

    return novo


def revisar_genero_sequencia(originais, traduzidas, memoria_livro=None, capitulo=""):
    """
    Revisão GLOBAL ordenada do capítulo/arquivo interno.
    VERSÃO 5:
    - mantém o ganho da V4;
    - fica mais conservadora para harém reverso/fantasia;
    - corrige forte apenas primeira pessoa do POV;
    - não feminiza terceiros só porque a narradora é mulher;
    - adiciona correções locais seguras: outro garota -> outro garoto, elas/eles por grupo.
    """
    if memoria_livro is None:
        memoria_livro = criar_memoria_livro()

    original_all = " ".join(str(x or "") for x in originais)
    traduzido_all = " ".join(str(x or "") for x in traduzidas)
    fantasia = detectar_cena_fantasia_ou_confusa(original_all, traduzido_all) or bool(memoria_livro.get("fantasia"))
    if fantasia:
        memoria_livro["fantasia"] = True

    pov_global, confianca_pov = detectar_pov_global_capitulo(originais, traduzidas, memoria_livro, capitulo)
    if pov_global in ["M", "F"]:
        memoria_livro.setdefault("pov_capitulos", {})[
            capitulo or f"cap_{len(memoria_livro.get('pov_capitulos', {})) + 1}"] = pov_global
        memoria_livro["ultimo_pov"] = pov_global

    memoria = {
        "historico": "",
        "alvo_dialogo": None,
        "forca_alvo": 0,
        "pov_m": 35 if pov_global == "M" else 0,
        "pov_f": 35 if pov_global == "F" else 0,
        "pov_global": pov_global,
        "fantasia": fantasia,
    }

    saida = []

    for original, traduzido in zip(originais, traduzidas):
        texto = str(traduzido or "")
        original = str(original or "")

        aprender_personagens_do_trecho(original, texto, memoria_livro)

        score_m, score_f = _pontuar_genero_pov(original, texto)
        memoria["pov_m"] = min(60, memoria.get("pov_m", 0) + score_m)
        memoria["pov_f"] = min(60, memoria.get("pov_f", 0) + score_f)

        if pov_global == "EXTERNO":
            genero_pov = None
        else:
            genero_pov = pov_global or detectar_genero_pov_seguro(original, texto, memoria)

        # Em fantasia/harém, correção de POV só deve atuar em primeira pessoa.
        texto = corrigir_genero_primeira_pessoa(texto, genero_pov)
        texto = corrigir_genero_primeira_pessoa_forte(texto, genero_pov, confianca=confianca_pov, fantasia=fantasia)

        # Diálogo/apelidos agora é conservador: depende do ORIGINAL, não do POV feminino.
        texto = corrigir_genero_por_memoria_dialogo(original, texto, memoria, memoria_livro)
        texto = corrigir_dialogo_feminino_forte(original, texto, memoria, memoria_livro)

        # Correções gramaticais seguras finais.
        texto = _corrigir_concordancia_local_segura(texto)
        texto = _corrigir_plural_grupo_seguro(original, texto, memoria)
        texto = _corrigir_primo_prima_seguro(original, texto, memoria)
        texto = corrigir_genero_sentido_cirurgico(original, texto, memoria, memoria_livro)
        texto = revisar_texto_final(texto)

        saida.append(texto)

        memoria["historico"] = (str(memoria.get("historico", "")) + " " + texto)[-16000:]
        memoria_livro["historico_livro"] = (str(memoria_livro.get("historico_livro", "")) + " " + texto)[-60000:]

        if not pov_global:
            memoria["pov_m"] = max(0, memoria.get("pov_m", 0) - 1)
            memoria["pov_f"] = max(0, memoria.get("pov_f", 0) - 1)

    return saida


def preparar_contexto_para_traducao(textos):
    """Junta parágrafos com separador do estilo Calibre."""
    limpos = []
    for t in textos:
        limpos.append(limpar_texto_pre_traducao(substituir_sites_por_marca(t)))
    return CALIBRE_SEPARATOR.join(limpos), limpos


def limpar_sites_soup(soup):
    """
    Remove propagandas/sites como OceanofPDF, z-library e links gigantes
    sem apagar o capítulo inteiro.
    """
    padrao_site = re.compile(
        r"(ocean\s*of\s*pdf|oceanofpdf|oceanpdf|z[\s\-_]*library|z[\s\-_]*lib|1lib|libgen|anna['’]?s[\s\-_]*archive|wattpad)",
        flags=re.I,
    )

    # Remove links que apontam para esses sites
    for tag in list(soup.find_all(["a", "span", "p", "div", "center", "font", "small", "i", "em", "b", "strong"])):
        txt = tag.get_text(" ", strip=True)
        attrs = " ".join(str(v) for v in tag.attrs.values())

        if padrao_site.search(attrs):
            tag.decompose()
            continue

        # Se a tag inteira é basicamente o site, remove a tag completa
        txt_limpo = re.sub(r"\s+", "", txt).lower()
        if txt and len(txt) <= 80 and padrao_site.search(txt_limpo):
            tag.decompose()
            continue

    # Limpa texto solto sem apagar o parágrafo todo
    for node in list(soup.find_all(string=True)):
        try:
            parent = getattr(node, "parent", None)
            parent_name = getattr(parent, "name", "") if parent else ""

            if parent_name in ["script", "style", "head", "meta", "link", "title"]:
                continue

            original = str(node)
            novo = substituir_sites_por_marca(original)

            if novo != original:
                if novo.strip():
                    node.replace_with(NavigableString(novo))
                else:
                    node.extract()
        except Exception:
            pass

    # Remove parágrafos/divs que ficaram vazios depois da limpeza
    for tag in list(soup.find_all(["p", "div", "span", "center", "font", "small"])):
        if not tag.get_text(" ", strip=True) and not tag.find(["img", "svg"]):
            tag.decompose()

    return soup


def texto_sujo(texto):
    if not texto:
        return True

    t_original = str(texto).strip()
    t = t_original.lower()
    compacto = re.sub(r"[\s\"'<>/\\:;,.()-]+", "", t)

    sujeiras = [
        "xml version", "encoding=", "<?xml",
        "<html", "xmlns", "doctype", "{{id_",
        "html public", "xhtml 1.1", "xhtml11.dtd",
        "w3.org/tr/xhtml11/dtd", "w3c//dtd",
    ]

    if t in ["html", "body", "head"]:
        return True

    for s in sujeiras:
        if s in t:
            return True

    if (
            "htmlpublic" in compacto
            or "w3cdtdxhtml" in compacto
            or "xhtml11dtd" in compacto
            or "w3orgtrxhtml11dtd" in compacto
    ):
        return True

    return False


def parece_nome_proprio_ou_lugar(texto):
    """
    Usado SOMENTE para não colocar nomes próprios/cidades/países/marcas no ponto de atenção.
    Não mexe na tradução.
    """
    if not texto:
        return False

    t = str(texto).strip()
    t = re.sub(r"[“”\"'.,;:!?()\[\]{}]", " ", t)
    t = re.sub(r"\s+", " ", t).strip()

    if not t:
        return False

    palavras = t.split()

    if len(palavras) > 7:
        return False

    conectores = {
        "de", "da", "do", "dos", "das",
        "van", "von", "del", "di", "la", "le",
        "of", "the", "and", "y", "e"
    }

    comuns_inicio_frase = {
        "The", "And", "But", "For", "This", "That", "There", "Then", "When",
        "Where", "What", "Why", "How", "He", "She", "They", "We", "You", "I",
        "A", "An", "In", "On", "At", "To", "From", "With", "Without",
        "Chapter", "Prologue", "Epilogue", "Cover", "Dedication"
    }

    palavras_reais = [p for p in palavras if p.lower() not in conectores]
    if not palavras_reais:
        return False

    if len(palavras_reais) == 1 and palavras_reais[0] in comuns_inicio_frase:
        return False

    for p in palavras:
        pl = p.lower()

        if pl in conectores:
            continue

        if re.match(r"^[A-Z]{2,8}$", p):
            continue

        if re.match(r"^[A-ZÁÀÂÃÉÊÍÓÔÕÚÇ][A-Za-zÀ-ÿ'’\-]{1,}$", p):
            continue

        if re.match(r"^[A-Z]\.?$", p):
            continue

        return False

    return True


def limpar_lixo_tecnico_bruto_html(html):
    """
    Remove somente lixo técnico de EPUB quebrado, antes do BeautifulSoup.
    Não altera texto de história e não altera a lógica de tradução.
    """
    if not html:
        return html

    html = re.sub(r"<\?xml[^>]*\?>", "", html, flags=re.I | re.S)
    html = re.sub(r"<!DOCTYPE[^>]*(?:>|$)", "", html, flags=re.I | re.S)

    # DTD solto como texto, inclusive com espaços/quebras estranhas.
    html = re.sub(
        r"(?is)\bhtml\s+PUBLIC\s*[\"']?\s*-\s*//\s*W3C\s*//\s*DTD\s+XHTML\s+1\.1\s*//\s*EN\s*[\"']?\s*[\"']?\s*https?\s*:\s*/\s*/\s*www\s*\.?\s*w3\s*\.?\s*org\s*/\s*TR\s*/\s*xhtml11\s*/\s*DTD\s*/\s*xhtml11\s*\.?\s*dtd\s*[\"']?",
        "",
        html,
    )

    html = re.sub(
        r"(?is)\bhtml\s+PUBLIC\s*[\"']?\s*-\s*//\s*W3C\s*//\s*DTD\s+XHTML\s+1\.1\s*//\s*EN\s*[\"']?",
        "",
        html,
    )

    return html


def limpar_lixo_tecnico_soup(soup):
    """
    Remove lixo técnico visível já dentro do BeautifulSoup.
    Não mexe em <style>, <head>, CSS real, classes ou layout.
    """
    for node in list(soup.find_all(string=True)):
        try:
            if isinstance(node, (Comment, Doctype, Declaration, ProcessingInstruction)):
                node.extract()
                continue

            texto = str(node)
            limpo = re.sub(r"\s+", " ", texto).strip()
            compacto = re.sub(r"[\s\"'<>/\\:;,.()-]+", "", limpo).lower()

            if not limpo:
                continue

            parent = node.parent
            parent_name = getattr(parent, "name", "") or ""

            if parent_name in ["style", "script", "head", "meta", "link", "title"]:
                continue

            if (
                    "htmlpublic" in compacto
                    or "w3cdtdxhtml" in compacto
                    or "xhtml11dtd" in compacto
                    or "w3orgtrxhtml11dtd" in compacto
                    or re.search(r"\bhtml\s+PUBLIC\b", limpo, flags=re.I)
                    or re.search(r"\bXHTML\s+1\.1\b", limpo, flags=re.I)
                    or re.search(r"\bxhtml11\s*\.?\s*dtd\b", limpo, flags=re.I)
            ):
                node.extract()
                continue

            if limpo.lower() == "cover":
                node.replace_with("Capa")

        except Exception:
            pass

    return soup


def resumo_erros(erros, limite=5):
    if not erros:
        return ""

    partes = ["\n\n⚠️ Pontos com atenção:"]

    for erro in erros[-limite:]:
        partes.append(
            f"\n📁 Arquivo: {erro.get('arquivo', 'não identificado')}\n"
            f"📖 Capítulo: {erro.get('capitulo', 'Capítulo não identificado')}\n"
            f"🧩 Trecho: {erro.get('texto', 'não identificado')}\n"
            f"📝 Motivo: {erro.get('motivo', 'não informado')}"
        )

    if len(erros) > limite:
        partes.append(f"\n… +{len(erros) - limite} ponto(s) no log.")

    return "\n".join(partes)


def request_url(url, data=None, headers=None, method="GET"):
    headers = headers or {}

    if method == "GET":
        if data:
            url += "?" + urllib.parse.urlencode(data)
        req = urllib.request.Request(url, headers=headers, method="GET")
    else:
        if isinstance(data, dict):
            body = urllib.parse.urlencode(data).encode("utf-8")
        elif isinstance(data, str):
            body = data.encode("utf-8")
        else:
            body = data
        req = urllib.request.Request(url, data=body, headers=headers, method="POST")

    with urllib.request.urlopen(req, timeout=REQUEST_TIMEOUT) as response:
        return response.read().decode("utf-8", errors="ignore")


def google_new_translate(texto):
    url = "https://translate-pa.googleapis.com/v1/translate"
    headers = {
        "Accept": "*/*",
        "Accept-Language": "en-US,en;q=0.9",
        "Content-Type": "application/x-www-form-urlencoded",
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) Chrome/133.0.0.0 Safari/537.36",
    }
    data = {
        "params.client": "gtx",
        "query.source_language": "en",
        "query.target_language": "pt",
        "query.display_language": "pt-BR",
        "data_types": "TRANSLATION",
        "key": "AIzaSyDLEeFI5OtFBwYBIoK_jj5m32rZK5CkCXA",
        "query.text": texto,
    }
    resposta = request_url(url, data=data, headers=headers, method="GET")
    return json.loads(resposta)["translation"]


def google_html_translate(texto):
    url = "https://translate-pa.googleapis.com/v1/translateHtml"
    headers = {
        "Accept": "*/*",
        "Accept-Language": "en-US,en;q=0.9",
        "Content-Type": "application/json+protobuf",
        "X-Goog-Api-Key": "AIzaSyATBXajvzQLTDHEQbcpq0Ihe0vWDHmO520",
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) Chrome/133.0.0.0 Safari/537.36",
    }
    body = json.dumps([[[texto], "en", "pt"], "wt_lib"])
    resposta = request_url(url, data=body, headers=headers, method="POST")
    return json.loads(resposta)[0][0]


def google_old_translate(texto):
    url = "https://translate.googleapis.com/translate_a/single"
    headers = {
        "Accept": "*/*",
        "Accept-Language": "en-US,en;q=0.9",
        "Content-Type": "application/x-www-form-urlencoded",
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) Chrome/111.0.0.0 Safari/537.36",
    }
    data = {
        "client": "gtx",
        "sl": "en",
        "tl": "pt",
        "dt": "t",
        "dj": 1,
        "q": texto,
    }
    method = "GET" if len(texto) <= 1800 else "POST"
    resposta = request_url(url, data=data, headers=headers, method=method)
    dados = json.loads(resposta)
    return "".join(item["trans"] for item in dados["sentences"])


def traduzir_google(texto, mecanismo):
    if mecanismo == "google_html":
        return google_html_translate(texto)
    if mecanismo == "google_old":
        return google_old_translate(texto)
    return google_new_translate(texto)


def ordem_fallback(mecanismo_principal):
    todos = ["google_new", "google_html", "google_old"]
    ordem = [mecanismo_principal] + [m for m in todos if m != mecanismo_principal]
    return ordem


def traduzir_com_retry(texto, mecanismo):
    ultimo_erro = None
    texto = substituir_sites_por_marca(texto)

    for mecanismo_teste in ordem_fallback(mecanismo):
        for tentativa in range(REQUEST_ATTEMPTS):
            try:
                traducao = traduzir_google(texto, mecanismo_teste)

                if traducao and traducao.strip() and traducao.strip() != texto.strip():
                    return revisar_texto_final(traducao), None

                ultimo_erro = f"{nome_mecanismo(mecanismo_teste)} voltou igual ao original"

            except Exception as erro:
                ultimo_erro = f"{nome_mecanismo(mecanismo_teste)}: {str(erro)[:100]}"

            if tentativa < REQUEST_ATTEMPTS - 1:
                time.sleep(2 + tentativa * 2)

    return revisar_texto_final(texto), ultimo_erro or "falha desconhecida"


def traduzir_com_fallback(texto, mecanismo):
    traducao, erro = traduzir_com_retry(texto, mecanismo)

    if not erro:
        return traducao, None

    partes = [texto]
    traduzidas = []
    falhas = 0

    for parte in partes:
        if not parte.strip():
            continue

        t, e = traduzir_com_retry(parte, mecanismo)

        if e:
            traduzidas.append(revisar_texto_final(parte))
            falhas += 1
        else:
            traduzidas.append(t)

    if falhas:
        return " ".join(traduzidas), f"{falhas} frase(s) ficaram sem tradução"

    return " ".join(traduzidas), None


def criar_sep(i):
    return SEP_TEMPLATE.format(format(i, "05"))


def separar_por_sep(texto, quantidade):
    """
    Alinhamento parecido com o plugin do Calibre:
    ele junta trechos usando duas quebras de linha e depois separa de volta.
    """
    if quantidade <= 1:
        return [revisar_texto_final(texto)] if texto and texto.strip() else []

    partes = [p.strip() for p in re.split(r"\n\s*\n+", texto) if p.strip()]

    if len(partes) == quantidade:
        return partes

    if len(partes) > quantidade:
        return partes[:quantidade - 1] + ["\n\n".join(partes[quantidade - 1:])]

    return partes


def precisa_alerta_revisao(original, texto_final):
    """Evita ponto de atenção falso. Só avisa quando sobrou inglês/site/lixo."""
    if not texto_final or texto_sujo(texto_final):
        return False

    if re.search(r"oceanofpdf|z-library|1lib|z-lib|ocean\s*pdf", texto_final, flags=re.I):
        return True

    if re.search(r"[a-záàâãéêíóôõúç]{3,}[A-ZÁÀÂÃÉÊÍÓÔÕÚÇ][a-záàâãéêíóôõúç]{2,}", texto_final):
        return True

    palavras_ingles = re.findall(
        r"\b(the|and|with|your|you|she|he|they|this|that|was|were|have|from|into|would|could|should|because|before|after|when|where|what)\b",
        texto_final,
        flags=re.I,
    )
    if len(palavras_ingles) >= 2 and not parece_nome_proprio_ou_lugar(texto_final):
        return True

    if "armas" in detectar_contexto_original(original):
        if re.search(r"\b(chute|chutes|pontapé|pontapés)\b", texto_final, flags=re.I):
            return True

    if texto_final.strip().lower() == str(original).strip().lower():
        if re.search(r"\b(the|and|with|you|your|she|he|they|was|were|from)\b", original, flags=re.I):
            return True

    return False


def detectar_trechos_nao_traduzidos(original, texto_final):
    """
    Detecta frases/palavras que provavelmente ficaram em inglês depois da tradução.
    Retorna uma lista curta para colocar no log final.
    """
    if not texto_final:
        return []

    texto = str(texto_final)

    padroes = [
        r"\b(the|and|with|your|you|she|he|they|this|that|was|were|have|from|into|would|could|should|because|before|after|when|where|what|why|how|then|there|here)\b",
        r"\b(I|I'm|I've|I'll|I'd|don't|didn't|can't|couldn't|shouldn't|won't|wasn't|weren't|isn't|aren't)\b",
    ]

    encontrados = []

    for p in padroes:
        for m in re.finditer(p, texto, flags=re.I):
            trecho = m.group(0).strip()
            if trecho and trecho.lower() not in [e.lower() for e in encontrados]:
                encontrados.append(trecho)

    # Pega mini-frases ainda em inglês, mas evita nomes próprios curtos.
    possiveis = re.findall(
        r"\b(?:[A-Z]?[a-z]+(?:'t|'m|'re|'ve|'ll|'d)?\s+){1,5}(?:the|and|with|your|you|she|he|they|was|were|from|because|before|after)\b(?:\s+[A-Za-z']+){0,4}",
        texto,
        flags=re.I,
    )

    for trecho in possiveis:
        trecho = re.sub(r"\s+", " ", trecho).strip()
        if len(trecho) > 4 and trecho.lower() not in [e.lower() for e in encontrados]:
            if not parece_nome_proprio_ou_lugar(trecho):
                encontrados.append(trecho)

    return encontrados[:8]


def criar_erro_revisao(bloco_id, idx, original, texto_final, motivo_extra=None):
    nao_traduzidos = detectar_trechos_nao_traduzidos(original, texto_final)

    motivo = motivo_extra or "precisa de revisão"
    if nao_traduzidos:
        motivo = "trecho/palavra possivelmente não traduzido"

    return {
        "bloco": bloco_id,
        "trecho_num": idx,
        "motivo": motivo,
        "original": texto_curto(original, 700),
        "traducao": texto_curto(texto_final, 700),
        "nao_traduzidos": ", ".join(nao_traduzidos) if nao_traduzidos else "",
        "texto": texto_curto(texto_final, 420),
    }


def traduzir_bloco_sync(item):
    bloco_id, textos, mecanismo = item

    junto, textos_limpos = preparar_contexto_para_traducao(textos)
    traducao, erro = traduzir_com_retry(junto, mecanismo)

    if not erro:
        partes = separar_por_sep(traducao, len(textos_limpos))

        if len(partes) == len(textos_limpos):
            partes = [
                corrigir_coerencia_contextual(original, revisar_texto_final(parte))
                for original, parte in zip(textos_limpos, partes)
            ]
            return bloco_id, partes, []

    partes_finais = []
    erros = []

    for idx, texto in enumerate(textos_limpos, start=1):
        if texto_sujo(texto):
            partes_finais.append(texto)
            continue

        t, e = traduzir_com_fallback(texto, mecanismo)
        texto_final = corrigir_coerencia_contextual(texto, revisar_texto_final(t))
        partes_finais.append(texto_final)

        if e and precisa_alerta_revisao(texto, texto_final):
            erros.append(criar_erro_revisao(
                bloco_id,
                idx,
                texto,
                texto_final,
                "sobrou inglês/site/lixo técnico ou tradução incoerente"
            ))

    return bloco_id, partes_finais, erros


def texto_visivel(node):
    if not isinstance(node, NavigableString):
        return False

    if isinstance(node, (Comment, Doctype, Declaration, ProcessingInstruction)):
        return False

    texto = str(node).strip()

    if not texto:
        return False

    parent = node.parent

    if not parent:
        return False

    if parent.name in ["[document]", "script", "style", "code", "pre", "head", "meta", "link", "title"]:
        return False

    if texto_sujo(texto):
        return False

    if not re.search(r"[A-Za-z]", texto):
        return False

    return True


def parece_capitulo(texto):
    if not texto:
        return False

    t = re.sub(r"\s+", " ", str(texto)).strip().lower()

    padroes = [
        r"^chapter\s+",
        r"^cap[ií]tulo\s+",
        r"^prologue$",
        r"^pr[oó]logo$",
        r"^epilogue$",
        r"^ep[ií]logo$",
    ]

    return any(re.search(p, t) for p in padroes)


def contexto_capitulo(soup, arquivo_nome=""):
    for tag in soup.find_all(["h1", "h2", "h3", "h4", "title"]):
        txt = tag.get_text(" ", strip=True)
        if txt and parece_capitulo(txt):
            return texto_curto(txt, 120)

    nome = Path(str(arquivo_nome)).stem
    nome_limpo = nome.replace("_", " ").replace("-", " ")
    nome_limpo = re.sub(r"\s+", " ", nome_limpo).strip()

    if parece_capitulo(nome_limpo):
        return texto_curto(nome_limpo, 120)

    return "Capítulo não identificado"


def montar_blocos(nos):
    blocos = []
    bloco = []
    tamanho = 0

    for item in nos:
        _, _, texto = item
        extra = len(texto) + 30

        if bloco and tamanho + extra > MERGE_LENGTH:
            blocos.append(bloco)
            bloco = []
            tamanho = 0

        bloco.append(item)
        tamanho += extra

    if bloco:
        blocos.append(bloco)

    return blocos


async def traduzir_blocos(blocos, mecanismo, workers):
    loop = asyncio.get_running_loop()
    tarefas_textos = []

    for bloco_id, bloco in enumerate(blocos, start=1):
        textos = [texto for _, _, texto in bloco]
        tarefas_textos.append((bloco_id, textos, mecanismo))

    resultados = []

    with ThreadPoolExecutor(max_workers=workers) as executor:
        tarefas = [
            loop.run_in_executor(executor, traduzir_bloco_sync, item)
            for item in tarefas_textos
        ]

        for tarefa in asyncio.as_completed(tarefas):
            resultados.append(await tarefa)

    return resultados


def limpar_texto_pre_traducao(texto):
    """
    Limpeza ANTES da tradução, para imitar melhor o comportamento do Calibre:
    remove hifenização falsa e espaços quebrados antes de enviar ao Google.
    """
    if not texto:
        return texto

    texto = str(texto)
    texto = texto.replace("\u00ad", "")
    texto = texto.replace("‐", "-").replace("‑", "-")

    texto = re.sub(
        r"([A-Za-zÀ-ÿ]{2,})-\s+([a-záàâãéêíóôõúç]{2,})",
        r"\1\2",
        texto
    )

    texto = re.sub(r"\s+", " ", texto)
    return texto.strip()


def bloco_traduzivel(tag):
    if not tag or not getattr(tag, "name", None):
        return False

    if tag.name in ["script", "style", "code", "pre", "head", "meta", "link", "title"]:
        return False

    if tag.find(["img", "svg", "math"]):
        return False

    if tag.find(["p", "div", "li", "blockquote", "h1", "h2", "h3", "h4"]):
        return False

    texto = tag.get_text(" ", strip=True)

    if not texto or len(texto.strip()) < 2:
        return False

    if texto_sujo(texto):
        return False

    if not re.search(r"[A-Za-z]", texto):
        return False

    return True


def coletar_blocos_texto(soup):
    """
    Extração no estilo do Ebook Translator do Calibre.
    Prioriza parágrafos e blocos reais, não spans soltos.
    Isso evita perder contexto e reduz erro tipo shot -> chute.
    """
    tags_prioritarias = [
        "p", "pre", "blockquote",
        "h1", "h2", "h3", "h4", "h5", "h6",
        "li", "td", "th", "caption",
    ]
    tags_blocos = set(tags_prioritarias + ["div", "section", "article", "main"])
    blocos = []
    contador = 1

    def tem_bloco_filho(tag):
        for filho in tag.find_all(tags_blocos):
            if filho is not tag:
                return True
        return False

    candidatos = soup.find_all(tags_prioritarias + ["div"])

    for tag in candidatos:
        if not getattr(tag, "name", None):
            continue

        if tag.name in ["script", "style", "code", "head", "meta", "link", "title"]:
            continue

        if tag.name == "div" and tem_bloco_filho(tag):
            continue

        texto_bruto = tag.get_text(" ", strip=True)
        if not texto_bruto or len(texto_bruto.strip()) < 2:
            continue

        if texto_sujo(texto_bruto):
            continue

        if not re.search(r"[A-Za-z]", texto_bruto):
            continue

        texto = limpar_texto_pre_traducao(texto_bruto)
        texto = substituir_sites_por_marca(texto)

        if not texto or len(texto.strip()) < 2:
            continue

        blocos.append((contador, tag, texto))
        contador += 1

    if blocos:
        return blocos

    for node in soup.find_all(string=True):
        if not texto_visivel(node):
            continue

        texto = limpar_texto_pre_traducao(str(node))
        texto = substituir_sites_por_marca(texto)

        if len(texto.strip()) < 2:
            continue

        blocos.append((contador, node, texto))
        contador += 1

    return blocos


def substituir_texto_no_item(item_html, texto_final):
    """Mantém a tag e atributos, trocando só o conteúdo textual do bloco."""
    if hasattr(item_html, "clear") and hasattr(item_html, "append"):
        attrs = dict(getattr(item_html, "attrs", {}) or {})
        item_html.clear()
        for k, v in attrs.items():
            item_html[k] = v
        item_html.append(NavigableString(texto_final))
    else:
        item_html.replace_with(NavigableString(texto_final))


async def traduzir_html(html, mecanismo, arquivo_nome="", memoria_livro=None):
    html = limpar_lixo_tecnico_bruto_html(html)
    soup = BeautifulSoup(html, "html.parser")
    soup = limpar_sites_soup(soup)
    soup = limpar_lixo_tecnico_soup(soup)
    capitulo = contexto_capitulo(soup, arquivo_nome)

    # NOVA LÓGICA DE TESTE:
    # Traduz por blocos visuais inteiros, parecido com o Calibre.
    # Isso evita traduzir pedaços soltos de spans e reduz palavras coladas.
    nos = coletar_blocos_texto(soup)

    if not nos:
        return str(soup), 0, []

    blocos = montar_blocos(nos)
    workers = CONFIGS.get(mecanismo, CONFIGS["google_new"])["workers"]
    resultados = await traduzir_blocos(blocos, mecanismo, workers)

    mapa_blocos = {i: bloco for i, bloco in enumerate(blocos, start=1)}

    erros = []
    alterados = 0

    # VERSÃO 2: primeiro junta todos os trechos traduzidos em ordem,
    # depois aplica a memória longa no capítulo/arquivo inteiro.
    todos_itens = []
    todos_originais = []
    todos_traduzidos = []

    for bloco_id, partes_traduzidas, erros_bloco in sorted(resultados, key=lambda x: x[0]):
        bloco = mapa_blocos.get(bloco_id, [])

        if len(partes_traduzidas) != len(bloco):
            primeiro_texto = texto_curto(bloco[0][2] if bloco else "Trecho não identificado")
            erros.append({
                "capitulo": capitulo,
                "bloco": bloco_id,
                "trecho_num": "?",
                "motivo": "desalinhamento de partes",
                "texto": substituir_sites_por_marca(primeiro_texto),
            })
            continue

        for item, texto_traduzido in zip(bloco, partes_traduzidas):
            _, node_or_tag, original = item
            todos_itens.append(item)
            todos_originais.append(original)
            todos_traduzidos.append(texto_traduzido)

        for erro in erros_bloco:
            if texto_sujo(erro.get("texto", "")):
                continue

            if not parece_nome_proprio_ou_lugar(erro.get("texto", "")):
                erro["capitulo"] = capitulo
                erros.append(erro)

    todos_traduzidos = revisar_genero_sequencia(todos_originais, todos_traduzidos, memoria_livro=memoria_livro,
                                                capitulo=capitulo)

    for item, texto_traduzido in zip(todos_itens, todos_traduzidos):
        _, node_or_tag, original = item

        if texto_traduzido and texto_traduzido.strip():
            texto_final = revisar_texto_final(texto_traduzido)
            substituir_texto_no_item(node_or_tag, texto_final)

            if texto_final.strip() != original.strip():
                alterados += 1

    soup = limpar_sites_soup(soup)
    soup = limpar_lixo_tecnico_soup(soup)
    html_final = str(soup)
    return html_final, alterados, erros


def aplicar_css_calibre_like(book):
    """
    Ajuste visual leve para aproximar o EPUB do resultado do Calibre,
    sem mexer na tradução e sem apagar estilos originais.
    """
    css = """
    html, body {
        margin-left: 5% !important;
        margin-right: 5% !important;
        padding: 0 !important;
        line-height: 1.35 !important;
    }

    h1, h2, h3, h4 {
        text-align: center !important;
        margin-top: 10% !important;
        margin-bottom: 1.2em !important;
        font-weight: bold !important;
    }

    h1 + p, h2 + p, h3 + p,
    .subtitle, .sub-title, .author, .byline {
        text-align: center !important;
    }

    p {
        margin-top: 0.55em !important;
        margin-bottom: 0.55em !important;
    }

    i, em {
        font-style: italic !important;
    }

    blockquote, .quote, .epigraph, .dedication {
        font-style: italic !important;
        margin-left: 7% !important;
        margin-right: 7% !important;
    }

    /* Possíveis mensagens de celular. Só aplica se o EPUB tiver classes com esses nomes. */
    [class*="sms"], [class*="text"], [class*="message"],
    [class*="chat"], [class*="bubble"], [class*="phone"],
    [class*="msg"], [class*="imessage"] {
        display: block !important;
        width: fit-content !important;
        max-width: 82% !important;
        margin-top: 0.25em !important;
        margin-bottom: 0.25em !important;
        padding: 0.28em 0.7em !important;
        border-radius: 0.9em !important;
        background: #eeeeee !important;
        color: #111111 !important;
        text-align: left !important;
        font-style: normal !important;
    }
    """

    for item in book.get_items_of_type(ITEM_DOCUMENT):
        try:
            html = item.get_content().decode("utf-8", errors="ignore")
            soup = BeautifulSoup(html, "html.parser")

            style_tag = soup.new_tag("style")
            style_tag.string = css

            if soup.head:
                soup.head.append(style_tag)
            else:
                soup.insert(0, style_tag)

            item.set_content(str(soup).encode("utf-8"))

        except Exception:
            pass


def aplicar_estetica_celular_e_capitulo(book):
    css = """
    body {
        margin-left: 5% !important;
        margin-right: 5% !important;
        line-height: 1.35 !important;
    }

    h1, h2, h3, h4 {
        text-align: center !important;
        margin-top: 12% !important;
        margin-bottom: 1em !important;
    }

    .alma-capitulo {
        text-align: center !important;
        font-weight: bold !important;
        margin-top: 12% !important;
        margin-bottom: 0.4em !important;
        border-bottom: 1px solid #aaa !important;
        width: fit-content !important;
        margin-left: auto !important;
        margin-right: auto !important;
        padding-bottom: 0.25em !important;
    }

    .alma-nome-capitulo {
        text-align: center !important;
        font-style: italic !important;
        font-weight: bold !important;
        font-size: 1.25em !important;
        margin-bottom: 4em !important;
    }

    .alma-sms {
        display: block !important;
        width: fit-content !important;
        max-width: 78% !important;
        background: #eeeeee !important;
        color: #222 !important;
        border-radius: 999px !important;
        padding: 0.28em 0.75em !important;
        margin: 0.25em 0 0.25em 7% !important;
        text-align: left !important;
        font-style: normal !important;
        font-size: 0.92em !important;
        line-height: 1.15 !important;
    }
    """

    for item in book.get_items_of_type(ITEM_DOCUMENT):
        try:
            html = item.get_content().decode("utf-8", errors="ignore")
            soup = BeautifulSoup(html, "html.parser")

            style_tag = soup.new_tag("style")
            style_tag.string = css

            if soup.head:
                soup.head.append(style_tag)
            else:
                soup.insert(0, style_tag)

            textos = soup.find_all(["p", "div", "h1", "h2", "h3"])

            for i, tag in enumerate(textos):
                txt = tag.get_text(" ", strip=True)

                if re.search(r"cap[ií]tulo\s+\d+|pr[oó]logo|ep[ií]logo", txt, re.I):
                    tag["class"] = tag.get("class", []) + ["alma-capitulo"]

                    if i + 1 < len(textos):
                        prox = textos[i + 1]
                        prox_txt = prox.get_text(" ", strip=True)
                        if prox_txt and len(prox_txt) <= 40:
                            prox["class"] = prox.get("class", []) + ["alma-nome-capitulo"]

                if 2 <= len(txt) <= 95:
                    antes = textos[i - 1].get_text(" ", strip=True) if i > 0 else ""
                    depois = textos[i + 1].get_text(" ", strip=True) if i + 1 < len(textos) else ""

                    if (
                            len(antes) <= 95
                            and len(depois) <= 120
                            and not re.search(r"cap[ií]tulo|pr[oó]logo|ep[ií]logo", txt, re.I)
                    ):
                        tag["class"] = tag.get("class", []) + ["alma-sms"]

            item.set_content(str(soup).encode("utf-8"))

        except Exception:
            pass


def criar_pagina_marca():
    pagina = epub.EpubHtml(
        title="Alma Scriptum",
        file_name="alma_scriptum.xhtml",
        lang="pt-BR",
    )

    imagem_html = ""

    if MARCA_IMAGEM.exists():
        imagem_html = """
        <div style="text-align:center; margin:0; padding:0;">
            <img src="images/alma_scriptum.png"
            style="width:100%; max-width:900px; display:block; margin:0 auto;">
        </div>
        """

    pagina.content = f"""
    <html>
    <body style="margin:0; padding:0; background:#ffffff;">
        {imagem_html}
    </body>
    </html>
    """

    return pagina


def adicionar_pagina_marca(book):
    pagina = criar_pagina_marca()

    if MARCA_IMAGEM.exists():
        imagem = epub.EpubItem(
            uid="alma_img",
            file_name="images/alma_scriptum.png",
            media_type="image/png",
            content=MARCA_IMAGEM.read_bytes(),
        )
        book.add_item(imagem)

    book.add_item(pagina)

    spine = list(book.spine)

    if len(spine) > 1:
        spine.insert(1, pagina)
    else:
        spine.append(pagina)

    book.spine = spine


def extrair_capa_epub(caminho_epub):
    try:
        book = epub.read_epub(str(caminho_epub))
        imagens = list(book.get_items_of_type(ITEM_IMAGE))

        if not imagens:
            return None

        escolhida = None

        for img in imagens:
            nome = (img.file_name or "").lower()
            if "cover" in nome or "capa" in nome:
                escolhida = img
                break

        if escolhida is None:
            escolhida = imagens[0]

        ext = ".jpg"
        media = getattr(escolhida, "media_type", "") or ""

        if "png" in media:
            ext = ".png"
        elif "webp" in media:
            ext = ".webp"

        caminho = TEMP_DIR / f"capa_{uuid.uuid4().hex}{ext}"

        with open(caminho, "wb") as f:
            f.write(escolhida.get_content())

        return caminho

    except Exception:
        return None


async def atualizar_progresso(mensagem, mecanismo, i, total, erros):
    if not mensagem:
        return

    try:
        porcentagem = int((i / total) * 100)
        barra = barra_progresso(porcentagem)

        await mensagem.edit_text(
            f"📚 Alma Scriptum Translate\n\n"
            f"⚙️ Mecanismo: {nome_mecanismo(mecanismo)}\n"
            f"📖 Arquivo interno: {i}/{total}\n"
            f"📊 Progresso: {porcentagem}%\n\n"
            f"{barra}\n\n"
            f"✨ Traduzindo... aguarde.\n"
            f"🧾 Registro: {len(erros)} ponto(s) encontrado(s).\n"
            f"📄 O TXT final vai trazer somente palavras/frases possivelmente não traduzidas."
        )
    except Exception:
        pass


def salvar_log(nome_base, erros):
    if not erros:
        return None

    apenas_nao_traduzidos = [
        erro for erro in erros
        if erro.get("nao_traduzidos")
    ]

    if not apenas_nao_traduzidos:
        return None

    caminho = TEMP_DIR / f"palavras_nao_traduzidas_{uuid.uuid4().hex}.txt"

    with open(caminho, "w", encoding="utf-8") as f:
        f.write("PALAVRAS / FRASES POSSIVELMENTE NÃO TRADUZIDAS — ALMA SCRIPTUM\n")
        f.write(f"Livro: {nome_base}\n")
        f.write("=" * 70 + "\n\n")

        for i, erro in enumerate(apenas_nao_traduzidos, start=1):
            f.write(f"PONTO {i}\n")
            f.write("-" * 70 + "\n")
            f.write(f"Arquivo interno: {erro.get('arquivo', 'não identificado')}\n")
            f.write(f"Capítulo: {erro.get('capitulo', 'Capítulo não identificado')}\n")
            f.write(f"Palavra/frase possível: {erro.get('nao_traduzidos', '')}\n")

            if erro.get("original"):
                f.write("\nOriginal:\n")
                f.write(str(erro.get("original", "")).strip() + "\n")

            if erro.get("traducao"):
                f.write("\nTradução:\n")
                f.write(str(erro.get("traducao", "")).strip() + "\n")

            f.write("\n" + "=" * 70 + "\n\n")

    return caminho


def _normalizar_zip_path(caminho):
    return str(caminho).replace("\\", "/").lstrip("/")


def _encontrar_opf_no_epub(arquivos):
    container_path = "META-INF/container.xml"

    if container_path not in arquivos:
        return None

    try:
        soup = BeautifulSoup(arquivos[container_path].decode("utf-8", errors="ignore"), "xml")
        rootfile = soup.find("rootfile")
        if rootfile and rootfile.get("full-path"):
            return _normalizar_zip_path(rootfile.get("full-path"))
    except Exception:
        return None

    return None


def atualizar_titulo_epub_zip(arquivos, titulo_final):
    opf_path = _encontrar_opf_no_epub(arquivos)

    if not opf_path or opf_path not in arquivos:
        return arquivos

    try:
        soup = BeautifulSoup(arquivos[opf_path].decode("utf-8", errors="ignore"), "xml")
        titulo_limpo = Path(titulo_final).stem

        title_tag = soup.find("dc:title")
        if title_tag:
            title_tag.string = titulo_limpo
        else:
            metadata = soup.find("metadata")
            if metadata:
                novo_title = soup.new_tag("dc:title")
                novo_title.string = titulo_limpo
                metadata.append(novo_title)

        arquivos[opf_path] = str(soup).encode("utf-8")

    except Exception as erro:
        print(f"⚠️ Não consegui renomear título interno: {erro}")

    return arquivos


def adicionar_pagina_marca_zip(arquivos):
    if not MARCA_IMAGEM.exists():
        return arquivos

    opf_path = _encontrar_opf_no_epub(arquivos)

    if not opf_path or opf_path not in arquivos:
        return arquivos

    try:
        opf_dir = str(Path(opf_path).parent).replace("\\", "/")
        if opf_dir == ".":
            opf_dir = ""

        pagina_rel = "alma_scriptum.xhtml"
        imagem_rel = "images/alma_scriptum.png"

        pagina_path = _normalizar_zip_path(f"{opf_dir}/{pagina_rel}" if opf_dir else pagina_rel)
        imagem_path = _normalizar_zip_path(f"{opf_dir}/{imagem_rel}" if opf_dir else imagem_rel)

        pagina_html = (
            '<?xml version="1.0" encoding="utf-8"?>\n'
            '<html xmlns="http://www.w3.org/1999/xhtml">\n'
            '<head><title>Alma Scriptum</title></head>\n'
            '<body style="margin:0; padding:0; background:#ffffff;">\n'
            '<div style="text-align:center; margin:0; padding:0;">\n'
            f'<img src="{imagem_rel}" alt="Alma Scriptum" '
            'style="width:100%; max-width:900px; display:block; margin:0 auto;" />\n'
            '</div>\n'
            '</body>\n'
            '</html>\n'
        )

        soup = BeautifulSoup(arquivos[opf_path].decode("utf-8", errors="ignore"), "xml")
        manifest = soup.find("manifest")
        spine = soup.find("spine")

        if manifest:
            for old in manifest.find_all("item"):
                if old.get("id") in ["alma_scriptum_page", "alma_scriptum_img"]:
                    old.decompose()

            item_img = soup.new_tag("item")
            item_img["id"] = "alma_scriptum_img"
            item_img["href"] = imagem_rel
            item_img["media-type"] = "image/png"
            manifest.append(item_img)

            item_page = soup.new_tag("item")
            item_page["id"] = "alma_scriptum_page"
            item_page["href"] = pagina_rel
            item_page["media-type"] = "application/xhtml+xml"
            manifest.append(item_page)

        if spine:
            for old in spine.find_all("itemref"):
                if old.get("idref") == "alma_scriptum_page":
                    old.decompose()

            itemref = soup.new_tag("itemref")
            itemref["idref"] = "alma_scriptum_page"

            refs = spine.find_all("itemref")

            # coloca a página da marca depois do primeiro item do spine
            # para não quebrar a abertura/capa original do EPUB
            if refs:
                refs[0].insert_after(itemref)
            else:
                spine.append(itemref)

        arquivos[opf_path] = str(soup).encode("utf-8")
        arquivos[pagina_path] = pagina_html.encode("utf-8")
        arquivos[imagem_path] = MARCA_IMAGEM.read_bytes()

    except Exception as erro:
        print(f"⚠️ Não consegui adicionar a marca no EPUB preservado: {erro}")

    return arquivos


# ==================================================
# PRÉ-SCAN DO EPUB INTEIRO — V5.4
# ==================================================
# Esta etapa roda ANTES da tradução. Ela monta uma memória global do livro
# usando o texto original em inglês. Assim o revisor não depende só do bloco atual.
# Importante: não traduz, não mexe no HTML e não altera frases.

def _texto_plano_html_para_memoria(html):
    try:
        html = limpar_lixo_tecnico_bruto_html(html)
        soup = BeautifulSoup(html, "html.parser")
        for tag in soup.find_all(["script", "style", "head", "meta", "link", "title"]):
            tag.decompose()
        txt = soup.get_text(" ", strip=True)
        txt = substituir_sites_por_marca(txt)
        txt = re.sub(r"\s+", " ", txt).strip()
        return txt
    except Exception:
        return ""


def _sentencas_para_memoria(texto):
    texto = re.sub(r"\s+", " ", str(texto or " ")).strip()
    if not texto:
        return []
    partes = re.split(r"(?<=[.!?])\s+|[\n\r]+", texto)
    return [p.strip() for p in partes if len(p.strip()) >= 8]


def _aprender_genero_por_sentenca(sentenca, memoria_livro):
    if not sentenca or not memoria_livro:
        return
    nomes = extrair_nomes_provaveis(sentenca)
    if not nomes:
        return

    s = sentenca
    sl = s.lower()

    # Relações fortes no original. Isso é mais confiável que olhar tradução pronta.
    rel_m = re.search(r"\b(son|boy|boys|guy|guys|man|men|brother|uncle|father|dad|daddy|husband|boyfriend|prince)\b",
                      sl)
    rel_f = re.search(r"\b(daughter|girl|girls|woman|women|sister|aunt|mother|mom|mommy|wife|girlfriend|princess)\b",
                      sl)

    for nome in nomes:
        # Janela ao redor do nome, mas também considera frase inteira quando curta.
        idx = sl.find(nome.lower())
        if idx >= 0:
            janela = sl[max(0, idx - 140): idx + 180]
        else:
            janela = sl[:260]

        # Padrões de pronome perto do nome.
        if re.search(r"\b(he|him|his|himself)\b", janela) or rel_m:
            reforcar_personagem(memoria_livro, nome, "M", 4, "pre-scan masculino")
        if re.search(r"\b(she|her|hers|herself)\b", janela) or rel_f:
            reforcar_personagem(memoria_livro, nome, "F", 4, "pre-scan feminino")

    # Padrões comuns: "Tyler and Josh", "Tyler, Josh and Ethan" em harém reverso.
    if len(nomes) >= 2 and re.search(r"\b(boys|guys|men|boyfriends|husbands|brothers)\b", sl):
        for nome in nomes:
            reforcar_personagem(memoria_livro, nome, "M", 5, "grupo masculino pre-scan")


def pre_escanear_memoria_livro(arquivos, documentos):
    memoria = criar_memoria_livro()
    textos = []

    for nome in documentos:
        try:
            conteudo = arquivos[nome].decode("utf-8", errors="ignore")
        except Exception:
            continue
        txt = _texto_plano_html_para_memoria(conteudo)
        if txt:
            textos.append(txt[:250000])

    texto_total = " ".join(textos)
    texto_total_l = texto_total.lower()

    # Detecta fantasia/harém para deixar correções mais conservadoras.
    if detectar_cena_fantasia_ou_confusa(texto_total_l, ""):
        memoria["fantasia"] = True

    # Aprende nomes/gênero antes de traduzir.
    for sentenca in _sentencas_para_memoria(texto_total[:700000]):
        _aprender_genero_por_sentenca(sentenca, memoria)

    # Heurística de POV dominante. Serve apenas para primeira pessoa.
    primeira = len(re.findall(r"\b(i|i'm|i’ve|i'll|my|me)\b", texto_total_l, flags=re.I))
    pistas_m = len(re.findall(
        r"\b(my\s+(?:dick|cock|penis)|i'?m\s+(?:a\s+)?(?:man|guy|boy|father|dad|husband|boyfriend)|single\s+dad|boxer\s+briefs?)\b",
        texto_total_l, flags=re.I))
    pistas_f = len(re.findall(
        r"\b(my\s+(?:bra|pussy|period)|i'?m\s+(?:a\s+)?(?:woman|girl|mother|mom|wife|girlfriend)|pregnant|single\s+mom)\b",
        texto_total_l, flags=re.I))
    if primeira >= 20:
        if pistas_m >= pistas_f + 2:
            memoria["pov_dominante"] = "M"
        elif pistas_f >= pistas_m + 2:
            memoria["pov_dominante"] = "F"

    # Grupo masculino/feminino global pelo dicionário aprendido.
    masc = []
    fem = []
    for nome, dados in memoria.get("personagens", {}).items():
        g, conf = genero_personagem(memoria, nome)
        if g == "M" and conf >= 4:
            masc.append(nome)
        elif g == "F" and conf >= 4:
            fem.append(nome)

    # Em harém reverso, ter 2+ homens recorrentes já é pista forte para eles/garotos.
    if len(masc) >= 2:
        memoria["grupo_masculino_global"] = True
    if len(fem) >= 2 and len(fem) > len(masc):
        memoria["grupo_feminino_global"] = True

    # Pistas diretas do texto inteiro.
    if re.search(r"\b(my\s+boys|the\s+boys|the\s+guys|my\s+men|reverse\s+harem|harem)\b", texto_total_l, flags=re.I):
        memoria["grupo_masculino_global"] = True

    memoria["pre_scan_feito"] = True
    print(
        "🧠 Pré-scan memória: "
        f"{len(masc)} masc / {len(fem)} fem | "
        f"grupo_masc={memoria.get('grupo_masculino_global')} | "
        f"pov={memoria.get('pov_dominante')} | fantasia={memoria.get('fantasia')}",
        flush=True,
    )
    if masc[:8]:
        print("👥 Homens detectados:", ", ".join(masc[:8]), flush=True)
    if fem[:8]:
        print("👥 Mulheres detectadas:", ", ".join(fem[:8]), flush=True)

    return memoria


def _registrar_correcao(memoria_livro, antes, depois, motivo):
    if not memoria_livro or antes == depois:
        return depois
    memoria_livro["correcoes_genero"] = memoria_livro.get("correcoes_genero", 0) + 1
    dbg = memoria_livro.setdefault("correcoes_debug", [])
    if len(dbg) < 80:
        dbg.append(motivo)
    return depois


async def traduzir_epub(entrada, saida, mecanismo, user_id, mensagem=None, adicionar_marca=True, nome_original=None):
    erros = []
    traduzidos = 0

    extensoes_html = (".xhtml", ".html", ".htm")

    with zipfile.ZipFile(str(entrada), "r") as zip_in:
        nomes_originais = zip_in.namelist()
        arquivos = {nome: zip_in.read(nome) for nome in nomes_originais}

    documentos = [
        nome for nome in nomes_originais
        if nome.lower().endswith(extensoes_html)
           and not nome.lower().endswith("nav.xhtml")
    ]

    total = len(documentos) or 1

    # Memória temporária do livro inteiro: nasce aqui e morre quando termina o EPUB.
    # V5.4: antes de traduzir, fazemos um pré-scan do livro inteiro para aprender nomes/grupos.
    memoria_livro = pre_escanear_memoria_livro(arquivos, documentos)

    for i, nome in enumerate(documentos, start=1):
        if user_id in cancelamentos:
            raise Exception("Tradução cancelada.")

        try:
            conteudo = arquivos[nome].decode("utf-8", errors="ignore")

            if conteudo.strip():
                traduzido, alterados, erros_html = await traduzir_html(
                    conteudo,
                    mecanismo,
                    nome,
                    memoria_livro=memoria_livro,
                )

                for erro in erros_html:
                    erro["arquivo"] = f"{i}/{total}"
                    erros.append(erro)

                if traduzido and traduzido != conteudo:
                    arquivos[nome] = traduzido.encode("utf-8")

                if alterados > 0:
                    traduzidos += 1

                print(f"✅ Traduzido {i}/{total}: {nome}")

        except Exception as erro:
            erros.append({
                "arquivo": f"{i}/{total}",
                "capitulo": "Capítulo não identificado",
                "bloco": "-",
                "trecho_num": "-",
                "motivo": str(erro)[:120],
                "texto": "erro geral no arquivo interno",
            })
            print(f"⚠️ Arquivo interno {i}/{total}: {str(erro)[:120]}")

        await atualizar_progresso(mensagem, mecanismo, i, total, erros)
        await asyncio.sleep(REQUEST_INTERVAL)

    if traduzidos == 0:
        raise Exception("Nenhum texto foi traduzido. Teste outro EPUB ou outro modo Google.")

    nome_base_para_titulo = nome_original or Path(entrada).name
    titulo_final = criar_nome_final(nome_base_para_titulo)
    for _nome_arq in list(arquivos.keys()):
        if _nome_arq.lower().endswith((".opf", ".ncx", ".xml")):
            try:
                _txt = arquivos[_nome_arq].decode("utf-8", errors="ignore")
                _txt = substituir_sites_por_marca(_txt)
                arquivos[_nome_arq] = _txt.encode("utf-8")
            except Exception:
                pass

    arquivos = atualizar_titulo_epub_zip(arquivos, titulo_final)

    if adicionar_marca:
        try:
            arquivos = adicionar_pagina_marca_zip(arquivos)
            print("✅ Página Alma Scriptum adicionada.")
        except Exception as erro:
            print("⚠️ Erro ao adicionar marca:", erro)

    nomes_finais = list(nomes_originais)
    for nome in arquivos:
        if nome not in nomes_finais:
            nomes_finais.append(nome)

    with zipfile.ZipFile(str(saida), "w", compression=zipfile.ZIP_DEFLATED) as zip_out:
        for nome in nomes_finais:
            zip_out.writestr(nome, arquivos[nome])

    print(f"🧠 Correções de gênero aplicadas: {memoria_livro.get('correcoes_genero', 0)}", flush=True)
    if memoria_livro.get("correcoes_debug"):
        print("🧪 Exemplos de correções:", "; ".join(memoria_livro.get("correcoes_debug", [])[:8]), flush=True)

    return erros


async def start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user_id = update.message.from_user.id

    if not usuario_liberado(user_id):
        await update.message.reply_text("⛔ Você não possui acesso ao Alma Scriptum Translate.")
        return

    if user_id not in usuarios:
        usuarios[user_id] = {"marca": False, "mecanismo": "google_new"}

    mecanismo = usuarios[user_id]["mecanismo"]
    marca = "✅ Ativada" if usuarios[user_id]["marca"] else "❌ Desativada"

    await update.message.reply_text(
        "📚 Alma Scriptum Translate\n\n"
        "✨ Modo organizado\n"
        "⚡ Mantém estrutura do EPUB\n🧹 Limpeza de sites ativada\n"
        "📖 EPUB Inglês → Português\n\n"
        f"⚙️ Mecanismo atual: {nome_mecanismo(mecanismo)}\n"
        f"🖼️ Marca: {marca}\n\n"
        "📤 Escolha o mecanismo e envie um EPUB.",
        reply_markup=teclado_principal(),
    )


async def botoes(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query

    try:
        await query.answer()
    except Exception:
        pass

    user_id = query.from_user.id

    if not usuario_liberado(user_id):
        await query.message.reply_text("⛔ Acesso negado.")
        return

    if user_id not in usuarios:
        usuarios[user_id] = {"marca": False, "mecanismo": "google_new"}

    if query.data == "set_google_new":
        usuarios[user_id]["mecanismo"] = "google_new"

    elif query.data == "set_google_html":
        usuarios[user_id]["mecanismo"] = "google_html"

    elif query.data == "set_google_old":
        usuarios[user_id]["mecanismo"] = "google_old"

    elif query.data == "marca":
        usuarios[user_id]["marca"] = not usuarios[user_id]["marca"]

    elif query.data == "cancelar":
        cancelamentos.add(user_id)
        await query.message.reply_text("🛑 Cancelamento solicitado. O bot vai parar no próximo arquivo interno.")
        return

    mecanismo = usuarios[user_id]["mecanismo"]
    marca = "✅ Ativada" if usuarios[user_id]["marca"] else "❌ Desativada"

    await query.message.reply_text(
        "📚 Alma Scriptum Translate\n\n"
        "✨ Modo organizado\n"
        "⚡ Mantém estrutura do EPUB\n🧹 Limpeza de sites ativada\n"
        "📖 EPUB Inglês → Português\n\n"
        f"⚙️ Mecanismo atual: {nome_mecanismo(mecanismo)}\n"
        f"🖼️ Marca: {marca}\n\n"
        "📤 Agora envie o EPUB.",
        reply_markup=teclado_principal(),
    )


async def receber_arquivo(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user_id = update.message.from_user.id

    if not usuario_liberado(user_id):
        await update.message.reply_text("⛔ Você não possui acesso.")
        return

    cancelamentos.discard(user_id)

    if user_id not in usuarios:
        usuarios[user_id] = {"marca": False, "mecanismo": "google_new"}

    documento = update.message.document

    if not documento.file_name.lower().endswith(".epub"):
        await update.message.reply_text("⚠️ Envie apenas arquivo EPUB.")
        return

    nome = limpar_nome(documento.file_name)

    entrada = TEMP_DIR / f"{uuid.uuid4()}_{nome}"
    saida = TEMP_DIR / f"PTBR_{nome}"

    mecanismo = usuarios[user_id]["mecanismo"]

    mensagem = await update.message.reply_text(
        "📚 EPUB recebido\n\n"
        f"⚙️ Mecanismo principal: {nome_mecanismo(mecanismo)}\n"
        "⚡ Tradução com fallback automático iniciada..."
    )

    arquivo = await documento.get_file()
    await arquivo.download_to_drive(str(entrada))

    log_path = None
    capa_path = None
    saida_final = None

    try:
        capa_path = extrair_capa_epub(entrada)

        erros = await traduzir_epub(
            entrada=entrada,
            saida=saida,
            mecanismo=mecanismo,
            user_id=user_id,
            mensagem=mensagem,
            adicionar_marca=usuarios[user_id]["marca"],
            nome_original=documento.file_name,
        )

        try:
            await mensagem.edit_text("📦 Enviando EPUB traduzido...")
        except Exception:
            pass

        nome_final = criar_nome_final(documento.file_name)
        saida_final = TEMP_DIR / nome_final

        try:
            saida.rename(saida_final)
        except Exception:
            saida_final = saida

        print("📌 Nome final enviado:", nome_final)

        if capa_path and capa_path.exists():
            try:
                with open(capa_path, "rb") as capa_file:
                    await update.message.reply_photo(
                        photo=capa_file,
                    )

            except Exception:
                pass

        with open(saida_final, "rb") as arquivo_saida:
            try:
                arquivo_telegram = InputFile(arquivo_saida, filename=nome_final)

                await update.message.reply_document(
                    document=arquivo_telegram,
                    caption="✨ Tradução concluída por Alma Scriptum Translate\n📝 Se houver palavras/frases não traduzidas, envio o TXT logo abaixo.",
                    read_timeout=300,
                    write_timeout=300,
                    connect_timeout=120,
                    pool_timeout=120,
                )

            except (NetworkError, TimedOut):
                await update.message.reply_text(
                    "⚠️ O EPUB foi traduzido, mas o Telegram falhou ao enviar."
                )

        if erros:
            log_path = salvar_log(nome_final, erros)

            if log_path and log_path.exists():
                with open(log_path, "rb") as log_file:
                    await update.message.reply_document(
                        document=log_file,
                        filename="Palavras não traduzidas ✦ Alma Scriptum.txt",
                        caption="📝 TXT enviado junto com o EPUB: somente palavras/frases possivelmente não traduzidas.",
                    )
        else:
            await update.message.reply_text("✅ EPUB entregue sem erros detectados.")

    except Exception as erro:
        await update.message.reply_text(f"❌ {erro}")

    finally:
        try:
            entrada.unlink(missing_ok=True)
            saida.unlink(missing_ok=True)

            if saida_final:
                saida_final.unlink(missing_ok=True)

            if log_path:
                log_path.unlink(missing_ok=True)

            if capa_path:
                capa_path.unlink(missing_ok=True)

        except Exception:
            pass


async def erro_global(update: object, context: ContextTypes.DEFAULT_TYPE):
    print(f"Erro capturado: {context.error}")


def main():
    app = (
        ApplicationBuilder()
        .token(BOT_TOKEN)
        .read_timeout(300)
        .write_timeout(300)
        .connect_timeout(120)
        .pool_timeout(120)
        .build()
    )

    app.add_handler(CommandHandler("start", start))
    app.add_handler(CallbackQueryHandler(botoes))
    app.add_handler(MessageHandler(filters.Document.ALL, receber_arquivo))
    app.add_error_handler(erro_global)

    print("✅ Alma Scriptum Translate V5.3 GENERO CIRURGICO ONLINE!")

    app.run_polling()


if __name__ == "__main__":
    main()
