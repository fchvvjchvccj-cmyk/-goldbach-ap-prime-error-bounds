from pathlib import Path
from hashlib import sha256
import re

from pypdf import PdfReader

base = Path("D:/goldbach-proofs/output/pdf/explicit-prime-power-bounds.pdf")
scratch_dir = Path("D:/codex/2026-12-07/goldbach-paper-01a24c")
new = scratch_dir / "proof-with-tasks.pdf"
rows = [
    ("1", "L-goldbach-cut-2ad0eab4fc1ead57a1ac07f4"),
    ("3", "L-goldbach-cut-0ad539d62a93ecfbfe274a9d"),
    ("117", "L-goldbach-cut-a524b481c147274b52d61807"),
    ("217", "L-goldbach-cut-6e0f1bf5168b5b9e6f14218d"),
    ("99", "L-goldbach-cut-e136ca2f49e6ecaaeabefe9c"),
]
baseline = PdfReader(base)
updated = PdfReader(new)
assert len(baseline.pages) == len(updated.pages) == 15
for i in range(14):
    assert baseline.pages[i].extract_text() == updated.pages[i].extract_text(), i + 1
    original_image = (scratch_dir / "review" / f"page-{i + 1:02d}.png").read_bytes()
    new_image = (scratch_dir / "table-review" / f"page-{i + 1:02d}.png").read_bytes()
    assert sha256(original_image).digest() == sha256(new_image).digest(), i + 1
last = updated.pages[-1].extract_text()
head = re.sub(r"\s+", "", last.split("任务对照表", 1)[0])
baseline_references = re.sub(r"\s+", "", baseline.pages[-1].extract_text().strip().rsplit("\n", 1)[0])
assert head == baseline_references
table = last.split("任务对照表", 1)[1]
assert re.findall(r"第\s*(\d+)\s*题\s*(L-goldbach-cut-[0-9a-f]+)", table) == rows, table
assert all(last.count(task_id) == 1 for _, task_id in rows)
assert not re.search(r"(?i)\blean\b|[a-z]:[\\/]", "\n".join(page.extract_text() for page in updated.pages))
print("前 14 页的文字和渲染一致，末页原有参考文献一致，五条对照数据完全匹配。")
print("新版 SHA-256", sha256(new.read_bytes()).hexdigest())

