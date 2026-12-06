from pathlib import Path

directory = Path("D:/codex/2026-12-07/goldbach-paper-01a24c")
source = directory / "01-intro.typ"
name = "fchvvjchvccj-cmyk"
original = source.read_text(encoding="utf-8-sig")
if name not in original:
    metadata = '#set document(title: "小奇模数下素数幂分布的显式误差界"'
    assert original.count(metadata) == 1
    updated = original.replace(metadata, metadata + f', author: "{name}"')
    old_gap = '#v(0.6em)\n#block[\n  #set text(size: 11.5pt)'
    signed_gap = f'''#v(0.18em)
#align(center)[
  #set par(first-line-indent: 0pt)
  #text(size: 11.8pt, "{name}")
]
#v(0.42em)
#block[
  #set text(size: 11.5pt)'''
    assert updated.count(old_gap) == 1
    updated = updated.replace(old_gap, signed_gap)
    source.write_text(updated, encoding="utf-8")

