from pathlib import Path
import re
from pypdf import PdfReader
import pdfplumber
from PIL import Image

directory = Path("D:/codex/2026-12-07/goldbach-paper-01a24c")
path = directory/"proof.pdf"
reader = PdfReader(path)
texts = []
for index, page in enumerate(reader.pages,1):
    t=page.extract_text()
    texts.append(t)
    raw_lines=[line.strip() for line in t.splitlines() if line.strip()]
    print(index, len(raw_lines), raw_lines[:2], raw_lines[-2:])
    for entry in page.get("/Annots",[]):
        ann=entry.get_object()
        action=ann.get("/A")
        if action and action.get("/S")=="/URI":
            url=action.get("/URI")
            assert url.startswith("https://"), url

text="\n".join(texts)
compact=re.sub(r"\s+","",text)
for regex in (r"(?i)\blean\b", r"[A-Za-z]:[\\/]", r"第\s*(1|3|99|117|217|九十九|一百一十七|二百一十七)\s*题",r"第一题|第三题|题号|研究条目|研究编号",r"\ufffd"):
    assert not re.search(regex, text),regex
assert all(s in compact for s in ("定理1.1","推论1.2","推论1.3","定理1.4","定理1.5","参考文献","摘要"))
assert 13<=len(reader.pages)<=16
print("页数、文本、路径与题目编号检查通过")
with pdfplumber.open(path) as pdf:
    for i,p in enumerate(pdf.pages,1):
        body=[c for c in p.chars if c["top"] < 770 and c["text"].strip()]
        low=min(c['x0'] for c in body); high=max(c['x1'] for c in body)
        print("版心范围",i,round(low,2),round(high,2),round(max(c['bottom'] for c in body),2))
        for c in body:
            if c["x0"] < 72 or c["x1"] > 523:
                print("越界候选",i,c["text"],round(c["x0"],2),round(c["x1"],2),round(c["top"],2))
    print("使用字体",sorted({c["fontname"] for p in pdf.pages for c in p.chars}))

pages=sorted((directory/"review").glob("page-*.png"))
for j in range(0,len(pages),2):
    thumb=Image.new('RGB',(1660,1190),'#dedede')
    for k,page in enumerate(pages[j:j+2]):
        img=Image.open(page).convert('RGB')
        img.thumbnail((810,1168))
        thumb.paste(img,(12+k*825,12))
    thumb.save(directory/"review"/f"pair-{j//2+1}.png")

