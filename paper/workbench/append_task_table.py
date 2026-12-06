from pathlib import Path

directory = Path("D:/codex/2026-12-07/goldbach-paper-01a24c")
source = directory / "04-end.typ"
table = """#block(above: 1.45em, breakable: false)[
  #heading(level: 1, numbering: none)[任务对照表]

  #numeral-table(
    (1fr, 2.9fr),
    ([题号], [任务 ID]),
    [第 1 题], raw("L-goldbach-cut-2ad0eab4fc1ead57a1ac07f4"),
    [第 3 题], raw("L-goldbach-cut-0ad539d62a93ecfbfe274a9d"),
    [第 117 题], raw("L-goldbach-cut-a524b481c147274b52d61807"),
    [第 217 题], raw("L-goldbach-cut-6e0f1bf5168b5b9e6f14218d"),
    [第 99 题], raw("L-goldbach-cut-e136ca2f49e6ecaaeabefe9c"),
  )
]
"""
content = source.read_text(encoding="utf-8-sig")
if table not in content:
    assert "[任务对照表]" not in content
    source.write_text(content.rstrip() + "\n\n" + table, encoding="utf-8")

