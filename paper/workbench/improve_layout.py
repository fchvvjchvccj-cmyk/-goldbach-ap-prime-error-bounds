from pathlib import Path
root=Path("D:/codex/2026-12-07/goldbach-paper-01a24c")

p=root/"03-cases.typ"
s=p.read_text(encoding="utf-8")
s=s.replace(
    "$ Q = {9,15,21,25,27,33,35,39,45,49,51,55,57,\n       63,65,69,75,77,81,85,87,91,93,95,99}. $ <e-qset>",
    "$ Q = & brace.l 9,15,21,25,27,33,35,39,45,49,51,55,57, \\\n       & 63,65,69,75,77,81,85,87,91,93,95,99 brace.r. $ <e-qset>"
)
s=s.replace(
    "$ Z^+ =\n  ceil(frac(159156 H^2+318311 A^+ H,M^2)) +\n  ceil(frac(628000 A^+,M)) + ceil(frac(6688676,v))\n  +P^+-floor(frac(486500 H,M))-728600. $ <e-zint>",
    "$ Z^+ &= ceil(frac(159156 H^2+318311 A^+ H,M^2)) +\n  ceil(frac(628000 A^+,M)) + ceil(frac(6688676,v)) \\\n  &quad +P^+-floor(frac(486500 H,M))-728600. $ <e-zint>"
)
s=s.replace("用 $log 105<4.655$、","用 $log 105<4.655$、")
p.write_text(s,encoding="utf-8")

p=root/"02-analysis.typ"
s=p.read_text(encoding="utf-8")
insertion="""若 $chi$ 由 $chi^*$ 诱导，则两者的 $L$ 函数只相差有限个形如 $1-chi^*(p)p^(-s)$ 的欧拉因子。这些因子在 $op("Re") s>0$ 不为零，因为 $abs(chi^*(p)p^(-s))<1$。因此可先对原始特征引用 (G)，再把零点条件转用于非原始特征。导子为 $1$ 的原始特征对应黎曼 $zeta$ 函数。处理其显式公式时，$s=1$ 的极点贡献主项。

"""
i=s.index("令 $chi$ 遍历模")
s=s[:i]+insertion+s[i:]
s=s.replace("的求和，计重数。对于 $3<=q<=99$ 的奇数且素因子个数不超过两个，当","的求和，计重数。\n\n设 $q$ 是满足 $3<=q<=99$、不同素因子个数不超过两个的奇数。当")
p.write_text(s,encoding="utf-8")

