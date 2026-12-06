from pathlib import Path

root = Path("D:/codex/2026-12-07/goldbach-paper-01a24c")
intro = root / "01-intro.typ"
s = intro.read_text(encoding="utf-8-sig")
paragraphs = s.split("\n")
for i,line in enumerate(paragraphs):
    if line.startswith("  *摘　要*"):
        paragraphs[i] = "  *摘　要*　本文证明关于小奇模数下素数幂分布的五项显式估计，并说明第 99 题如何为其余四题提供共同的有限区间估计。记 $E(x;q,a)=psi(x;q,a)-x/phi(q)$。由 Bennett、Martin、O’Bryant 和 Rechnitzer 的定理 1.9，奇数 $5<q<=100$ 及既约类 $a$ 在 $1<=x<=10^13$ 上满足 $abs(E(x;q,a))<=1.745 sqrt(x)$，即第 99 题。将该界限制到两个相邻区间直接推出第 1、117 题。再引用狄利克雷 $L$ 函数的零点结论和独立的显式估计，可在 $x>=10^12$ 上得到第 217 题的 $x/(3360 log x)$ 界，以及第 3 题对四个奇素数幂模数的 $x/(3360 log x)-log x$ 界。本文逐项核对模数、互素性和区间端点，并给出高区间补集的常数比较。"
s = "\n".join(paragraphs)
s = s.replace("本文在统一的切比雪夫函数记号下考察其中五个具体命题。","本文考察五个具体命题的真值及相互依赖，并以第 99 题的有限区间界为其余四题的共同输入。")
s = s.replace("算术级数中的素数；冯·芒戈尔特函数；狄利克雷特征；显式估计；区间算术","算术级数中的素数，冯·芒戈尔特函数，狄利克雷特征，显式估计，区间算术")
s = s.replace("为陈述无界区间的结果，记 (G) 为如下零点结论。","无界区间的证明使用如下狄利克雷零点定理，记为 (G)。")
s = s.replace("在第 4 节说明所用零点结果及其出处。","第 4 节给出此结果的出处及其在补集估计中的用法。")
s = s.replace("在 (G) 下，若 $q$", "若 $q$")
s = s.replace("五项命题的出处由表 1 给出。","表 1 给出研究编号和本文结论的对应。")
intro.write_text(s, encoding="utf-8")
ending = root / "04-end.typ"
s = ending.read_text(encoding="utf-8-sig")
s = s.replace("floor(lp/2^r)","floor(l p/2^r)").replace("ceil(hp/2^r)","ceil(h p/2^r)").replace('"（G）"',"G")
ending.write_text(s, encoding="utf-8")

