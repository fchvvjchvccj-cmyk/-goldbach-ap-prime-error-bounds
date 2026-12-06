from pathlib import Path
import sys
import typst

directory = Path(__file__).resolve().parent
parts = sorted(directory.glob("[0-9][0-9]-*.typ"))
source = "\n\n".join(p.read_text(encoding="utf-8-sig") for p in parts)
source = source.replace("\\,", " thin ")
source = source.replace("==>", "arrow.r.double")
source = source.replace("ord_p(q)", 'op("ord")_p(q)')
source = source.replace("Re s", 'op("Re") s').replace("Im rho", 'op("Im") rho')
paper = directory / "paper.typ"
paper.write_text(source, encoding="utf-8", newline="\n")
try:
    typst.compile(paper, output=sys.argv[1] if len(sys.argv) > 1 else directory.parent / "output/pdf/explicit-prime-power-bounds.pdf")
except Exception as exc:
    for property_name in dir(exc):
        if not property_name.startswith("_") and property_name not in {"add_note", "with_traceback"}:
            print(property_name, getattr(exc, property_name), file=sys.stderr)
    raise

