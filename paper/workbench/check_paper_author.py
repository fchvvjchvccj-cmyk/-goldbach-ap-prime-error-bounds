from pathlib import Path
import re

from pypdf import PdfReader

directory = Path("D:/codex/2026-12-07/goldbach-paper-01a24c")
old = PdfReader(directory / "proof-with-tasks.pdf")
new = PdfReader(directory / "proof-with-author.pdf")
name = "fchvvjchvccj-cmyk"
assert len(new.pages) == len(old.pages) == 15
assert new.metadata.author == name, new.metadata
old_text = [p.extract_text() for p in old.pages]
new_text = [p.extract_text() for p in new.pages]
assert name in new_text[0].splitlines()[1]
assert sum(t.count(name) for t in new_text) == 1
assert new_text[-1] == old_text[-1] and "任务对照表" in new_text[-1]
def strip_layout(text, page_num):
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    assert lines[-1] == str(page_num)
    return re.sub(r"\s+", "", "".join(lines[:-1]).replace(name, ""))
assert "".join(strip_layout(t,i) for i,t in enumerate(new_text,1)) == "".join(strip_layout(t,i) for i,t in enumerate(old_text,1))
changed = [i for i,(a,b) in enumerate(zip(old_text,new_text),1) if a != b]
print("页面",len(new.pages))
print("PDF 作者",new.metadata.author)
print("文本位置发生变化的页码",changed)

