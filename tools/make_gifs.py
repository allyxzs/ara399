#!/usr/bin/env python3
"""Gera assets/demo.gif e assets/print.png (820x460) da demo real.

Estilo: placa de museu/arquivo — latão gravado sobre madeira escura,
parafusos nos cantos, serifada. Sem gradientes nem efeitos.
"""
import subprocess
import sys
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

RAIZ = Path(__file__).resolve().parent.parent
LARG, ALT = 820, 460
MADEIRA = (36, 23, 8)
MADEIRA_CLARA = (46, 31, 20)
LATAO_FUNDO = (58, 42, 24)
LATAO = (176, 141, 62)
LATAO_ESCURO = (138, 109, 47)
GRAVADO = (232, 217, 174)
GRAVADO_FRACO = (201, 180, 124)


def fonte(tamanho, negrito=False, italico=False):
    if italico:
        nomes = ["/usr/share/fonts/truetype/dejavu/DejaVuSerif-Italic.ttf",
                 "/usr/share/fonts/truetype/dejavu/DejaVuSerif.ttf"]
    elif negrito:
        nomes = ["/usr/share/fonts/truetype/dejavu/DejaVuSerif-Bold.ttf",
                 "/usr/share/fonts/truetype/dejavu/DejaVuSerif.ttf"]
    else:
        nomes = ["/usr/share/fonts/truetype/dejavu/DejaVuSerif.ttf",
                 "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"]
    for nome in nomes:
        try:
            return ImageFont.truetype(nome, tamanho)
        except OSError:
            continue
    return ImageFont.load_default()


def quadro(linhas, destaque=None):
    img = Image.new("RGB", (LARG, ALT), MADEIRA)
    d = ImageDraw.Draw(img)
    # tábuas da madeira escura
    for y in range(0, ALT, 92):
        d.rectangle([0, y, LARG, y + 90], fill=MADEIRA_CLARA)
        d.line([0, y + 91, LARG, y + 91], fill=MADEIRA, width=2)
    # a placa de latão
    d.rectangle([34, 26, LARG - 35, ALT - 27], fill=LATAO_FUNDO,
                outline=LATAO, width=2)
    d.rectangle([44, 36, LARG - 45, ALT - 37], outline=LATAO_ESCURO, width=1)
    for cx, cy in [(60, 52), (LARG - 61, 52), (60, ALT - 53),
                   (LARG - 61, ALT - 53)]:
        d.ellipse([cx - 6, cy - 6, cx + 6, cy + 6], fill=LATAO_ESCURO)
        d.line([cx - 4, cy, cx + 4, cy], fill=LATAO_FUNDO, width=2)
    d.text((LARG // 2, 58), "ARA 399 · TIPOS HOMOTÓPICOS E FUNDAMENTOS",
           font=fonte(15, negrito=True), fill=GRAVADO, anchor="mm")
    d.line([90, 76, LARG - 90, 76], fill=LATAO_ESCURO, width=1)
    y = 94
    for i, linha in enumerate(linhas):
        cor = GRAVADO if i == destaque else GRAVADO_FRACO
        f = fonte(14, negrito=linha.startswith("VITRINE"))
        if linha.startswith("VITRINE"):
            cor = GRAVADO
        d.text((72, y), linha, font=f, fill=cor)
        y += 23
        if y > ALT - 62:
            break
    d.text((LARG // 2, ALT - 44),
           "ARA 399 · Igualdade é caminho · último objeto da vitrine",
           font=fonte(13, italico=True), fill=GRAVADO_FRACO, anchor="mm")
    return img


def main():
    demo = subprocess.run([str(RAIZ / "bin" / "ara399"), "demo"],
                          capture_output=True, text=True, check=True).stdout
    linhas = [l for l in demo.splitlines() if l.strip()]
    # print.png: a placa com as primeiras linhas da demo
    quadro(linhas[:13]).save(RAIZ / "assets" / "print.png")
    # demo.gif: as vitrines revelando-se, ~15 s no total
    paginas = [linhas[i:i + 12] for i in range(0, len(linhas), 12)]
    quadros = []
    for pagina in paginas:
        for corte in range(2, len(pagina) + 1, 2):
            quadros.append(quadro(pagina[:corte], destaque=corte - 1))
        quadros.append(quadro(pagina))
    duracao = max(300, 15000 // len(quadros))
    quadros[0].save(RAIZ / "assets" / "demo.gif", save_all=True,
                    append_images=quadros[1:], duration=duracao, loop=0)
    print(f"{len(quadros)} quadros, {duracao} ms cada, "
          f"total {len(quadros) * duracao / 1000:.1f} s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
