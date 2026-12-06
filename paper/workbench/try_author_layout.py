from pathlib import Path
from pypdf import PdfReader
import typst

directory = Path("D:/codex/2026-12-07/goldbach-paper-01a24c")
source = directory / "01-intro.typ"
old = source.read_text(encoding="utf-8-sig")
assembled = (directory / "paper.typ").read_text(encoding="utf-8")
def normalize(value):
    return (value.replace("\\,", " thin ").replace("==>", "arrow.r.double")
            .replace("ord_p(q)", 'op("ord")_p(q)')
            .replace("Re s", 'op("Re") s').replace("Im rho", 'op("Im") rho'))
assert normalize(old) in assembled
new_title = '''#align(center)[
  #set par(first-line-indent: 0pt, leading: 4.5pt)
  #text(font: ("Libertinus Serif", "Noto Sans SC"), size: 21pt, weight: 690)[小奇模数下素数幂分布的显式误差界]#linebreak()
  #text(size: 11.8pt, "fchvvjchvccj-cmyk")
]
#v(0.34em)
'''
first = old.index('#align(center)[\n  #text(font:')
last = old.index('#block[\n  #set text(size: 11.5pt)', first)
variants = {
    "compact": old.replace("#v(0.18em)", "#v(0.05em)").replace("#v(0.42em)", "#v(0.10em)"),
    "flush": old.replace("#v(0.18em)", "#v(0em)").replace("#v(0.42em)", "#v(0em)"),
    "title-block": old[:first] + new_title + old[last:],
    "abstract-tight": old[:first] + new_title
        + old[last:].replace("leading: 0.70em)", "leading: 0.64em)", 1),
}
baseline = PdfReader(directory / "proof-with-tasks.pdf")
base_text = [page.extract_text() for page in baseline.pages]
for name, updated in variants.items():
    path = directory / f"author-{name}.pdf"
    typst.compile(assembled.replace(normalize(old), normalize(updated)).encode("utf-8"), output=path, root=directory)
    doc = PdfReader(path)
    texts = [page.extract_text() for page in doc.pages]
    print(name, len(doc.pages), "最后公式在首页:", "(5)" in texts[0],
          "文本位置变化页数:", sum(a != b for a,b in zip(base_text,texts)))
    (directory / f"choice-{name}.txt").write_text(updated, encoding="utf-8")

