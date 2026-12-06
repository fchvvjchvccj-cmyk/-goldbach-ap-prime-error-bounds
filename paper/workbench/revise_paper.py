from pathlib import Path
from re import sub

root=Path("D:/codex/2026-12-07/goldbach-paper-01a24c")
def read(name):
    return (root/name).read_text(encoding="utf-8-sig")
def write(name,value):
    (root/name).write_text(value,encoding="utf-8")
def swap(s, old, new):
    if old not in s:
        raise ValueError(old)
    return s.replace(old,new)

intro_name="01-intro.typ"
s=read(intro_name)
s=swap(s,'margin: (x: 26mm, top: 23mm, bottom: 23mm)','margin: (x: 28mm, top: 25mm, bottom: 25mm)')
s=swap(s,'size: 12pt)','size: 12.6pt)')
s=swap(s,'leading: 0.71em, spacing: 0.70em','leading: 0.79em, spacing: 0.69em')
s=swap(s,'#set math.equation(numbering: "(1)", supplement: none)','''#set math.equation(numbering: "(1)", supplement: none)
#show ref: it => {
  let el = it.element
  if el != none and el.func() == math.equation {
    link(el.location(), numbering(el.numbering, ..counter(math.equation).at(el.location())))
  } else { it }
}''')
s=swap(s,'#let qed = box(inset: (left: 0.35em))[□]','#let qed = box(inset: (left: 0.35em))[□]')
lines=s.splitlines()
for i,line in enumerate(lines):
    if line.startswith("  *摘　要*"):
        lines[i]="  *摘　要*　本文证明小奇模数下算术级数中素数幂分布的五条显式误差界。记 $E(x;q,a)=psi(x;q,a)-x/phi(q)$。首先由 Bennett、Martin、O’Bryant 和 Rechnitzer 的定理 1.9，得到奇数 $5<q<=100$、既约类 $a$ 在 $1<=x<=10^13$ 上的统一界 $abs(E(x;q,a))<=1.745 sqrt(x)$。该界直接推出两个相邻区间上的 $4 sqrt(x)$ 估计。对 $x>=10^12$，结合狄利克雷 $L$ 函数的零点结论和独立的补集估计，进一步得到奇合数模数 $q<=105$ 的 $x/(3360 log x)$ 界，以及 $q=9,25,27,49$ 的 $x/(3360 log x)-log x$ 界。证明逐段给出所用估计，保留所有区间端点和互素条件。"
s="\n".join(lines)+"\n"
s=swap(s,"本文考察五个具体命题的真值及相互依赖，并以第 99 题的有限区间界为其余四题的共同输入。","本文先给出统一的有限区间界，再以它为共同输入推导另外四条估计。有限区间里的两个推论只需限制参数范围。两个无界区间的结论还须分别控制有限区间以外的参数。")
s=swap(s,"#statement([推论 1.2（两个相邻区间）], [\n设 $q$ 为奇合数且 $3 <= q <= 52$。对每个既约剩余类，在以下两个区间分别有 $abs(E(x;q,a)) <= 4 sqrt(x)$。\n$ \"（i）\" 10^10 <= x <= 10^11, quad \"（ii）\" 10^11 < x <= 10^12. $ <e-pair>\n])","""#statement([推论 1.2（含右端点的前一段）], [
设 $q$ 为奇合数且 $3 <= q <= 52$。对每个既约剩余类及 $10^10<=x<=10^11$，有
$ abs(E(x;q,a))<=4 sqrt(x). $
])

#statement([推论 1.3（与之相接的后一段）], [
在同一组模数和既约类条件下，对 $10^11<x<=10^12$，同样有
$ abs(E(x;q,a))<=4 sqrt(x). $
])""")
s=s.replace("定理 1.4（奇合数模数）","定理 1.5（奇合数模数）").replace("定理 1.3（奇素数幂模数）","定理 1.4（奇素数幂模数）")
a=s.index("表 1 给出研究编号和本文结论的对应。")
b=s.index("= 有限区间的平方根型估计",a)
s=s[:a]+"""表 1 汇集五条结论的参数范围。前两条推论共享定理 1.1 的统一界。定理 1.4 和定理 1.5 也在有限区间内使用定理 1.1，第 4 至第 6 节给出其余参数的补集估计。

#figure(
  numeral-table((1.00fr, 2.05fr, 1.62fr, 1.80fr),
    ([结论], [模数范围], [整数区间], [误差上界]),
    [定理 1.1], [奇数 $5<q<=100$], [$[1,10^13]$], [$1.745 sqrt(x)$],
    [推论 1.2], [奇合数 $3<=q<=52$], [$[10^10,10^11]$], [$4 sqrt(x)$],
    [推论 1.3], [奇合数 $3<=q<=52$], [$(10^11,10^12]$], [$4 sqrt(x)$],
    [定理 1.4], [奇合数素数幂 $3<=q<=51$], [$[10^12,+infinity)$], [$B_3360 (x)-log x$],
    [定理 1.5], [奇合数 $3<=q<=105$], [$[10^12,+infinity)$], [$B_3360 (x)$],
  ),
  caption: [五条显式估计及其适用范围],
)

""" +s[b:]
s=s.replace("== 相邻区间的两个推论","== 推论 1.2 和推论 1.3 的证明")
s=s.replace("设 $q$ 满足推论 1.2 的条件。","设 $q$ 满足两个推论共同的奇合数模数条件。")
s=s.replace("子区间（i）含 $x=10^11$，子区间（ii）从其右侧开始。","推论 1.2 包含 $x=10^11$，推论 1.3 的区间从其右侧开始。")
write(intro_name,s)

analysis_name="02-analysis.typ"
s=read(analysis_name)
s=s.replace("定理 1.4","定理 1.5").replace("定理 1.3","定理 1.4")
s=s.replace("第 99 题给出的","定理 1.1 给出的")
s=s.replace("本节列出两条解析输入，并将其中的平滑估计写成适于逐段比较的形式。","本节写出补集证明所用的解析输入。")
s=swap(s,"主项经平滑后为 $y K_delta(1)/v$，其中","""为看清积分的边界作用，可令 $r=log(n/y)$。在正方形 $[-delta/2,delta/2]^2$ 中，满足 $u+w>=r$ 的面积比例即第 $n$ 项的权。若 $r<=-delta$，面积比例为 $1$。若 $r>=delta$，比例为 $0$。对于中间两段，裁去或保留的是一个直角等腰三角形，故该权为
$ W_delta(r)=cases(
  1 & r<=-delta,
  1-frac((r+delta)^2,2delta^2) & -delta<r<=0,
  frac((delta-r)^2,2delta^2) & 0<r<delta,
  0 & r>=delta).
$
该权非负，因而 @e-compare-smooth 对恰好出现跳点的 $x$ 也适用。主项经平滑后为 $y K_delta(1)/v$，其中""")
s=swap(s,"对上端 $y=x e^delta$，用","""为核对第一项上界，利用恒等式
$ K_delta(1)=frac(2(cosh delta-1),delta^2)
     =1+frac(delta^2,12)+frac(delta^4,360)+dots. $
从 $delta^2/12$ 起，相邻项之比至多为 $delta^2/30$。求和即得 $K_delta(1)-1<=delta^2/8$，再乘上 $e^(delta/2)<=1+delta/2+delta^2/4$ 可得 @e-smooth-num 的后一式。对上端 $y=x e^delta$，用""")
write(analysis_name,s)

cases_name="03-cases.typ"
s=read(cases_name)
s=s.replace("定理 1.4","定理 1.5").replace("定理 1.3","定理 1.4")
s=s.replace("用不超过 $sqrt(99)$ 的奇素数 $3,5,7$ 筛去素数","列出不超过 $sqrt(99)$ 的奇素数 $3,5,7$ 的奇合数倍数并去重")
s=s.replace("相邻的三个闭区间都在 $10^13$ 前结束，最后一段以 $10^13$ 为右端点。","三个闭区间彼此相接，共同覆盖 $[T_q,10^13]$。")
s=swap(s,"= 第 99 题与补集估计的衔接\n\n== 第 3 题的证明","= 两条无界区间估计的证明\n\n== 奇素数幂模数")
s=s.replace("在 (G) 下，以 $H_99$ 表示定理 1.1 中的有限区间估计。固定","固定")
s=s.replace("$H_99$ 适用","定理 1.1 适用").replace("$H_99$ 包含","定理 1.1 包含")
s=s.replace("从 $H_99$ 取出","用定理 1.1 覆盖").replace("可以使用 $H_99$","可以使用定理 1.1")
s=s.replace("== 第 217 题的证明","== 不超过 105 的奇合数模数")
s=swap(s,"在这一式中，上界项向上取整，被扣除的正量向下取整。","""整数 $159156$ 和 $318311$ 分别控制二次项与交叉项。具体地，$M Z_q(H/M)$ 的对应部分为 $H^2/(2pi M)$ 与 $(M A_q)H/(pi M)$，它们的和至多为 @e-zint 中第一个向上取整的分数。在这一式中，上界项向上取整，被扣除的正量向下取整。""")
s=swap(s,"若 $100<q<=105$，则上一节对模 $105$ 的结论适用。","若 $100<q<=105$，则 $q=105$，上一小节的结果适用。")
write(cases_name,s)

end_name="04-end.typ"
s=read(end_name)
a=s.index("定理 1.1 由")
b=s.index("#heading",a)
s=s[:a]+"""统一的平方根界由已发表的有限区间定理推出。两个相邻区间保留同一求和与主项，故都由该界得到。对两条无界区间结论，有限区间内的平方根界经引理 3.1 转化为目标估计，剩余范围由独立估计覆盖。对四个奇素数幂，分母 $3361$ 提供了扣除 $log x$ 的余量。对较宽的模数范围，模 $105$ 单独适用节点证书与解析估计。

将定理 1.1 记为 $F$，两个相邻区间的推论记为 $S_1,S_2$，奇素数幂和奇合数的无界区间结论分别记为 $P$ 和 $C$。则证明中的依赖关系为
$ F arrow.r.double (S_1 and S_2), quad (F and G) arrow.r.double (P and C). $ <e-implications>
右侧蕴含使用文献给出的独立补集估计。由于 $F$ 已由定理 1.9 的有限区间结果确立，零点结论 (G) 及两种补集估计也各有出处，五条数学陈述均成立。#cref(1)#cref(3)#cref(4)#cref(5)#cref(6)#cref(7)

"""+s[b:]
s=s.replace("第 99 题在整数 $n$ 处的结论","统一平方根界在整数 $n$ 处的结论")
s=s.replace("对第 99 题的独立有限区间复算","对统一平方根界的独立有限区间复算")
s=s.replace("对第 3 题，在 $10^12$ 与 $T_q$ 之间还可用一个由 $H_99$ 自动满足的网格证书。","对素数幂模数，在 $10^12$ 与 $T_q$ 之间可由定理 1.1 构造一个网格证书。")
s=s.replace("$H_99$ 给出","定理 1.1 给出").replace("第 3 题的低段目标","定理 1.4 的低段目标")
s=s.replace("公开研究条目 6a9f17c7684bbd0ea37dee19，2026.","公开数学资料，2026.").replace("公开研究条目 ce118ba595c8acdefcfb4802，2026.","公开数学资料，2026.")
write(end_name,s)

for name in (intro_name,analysis_name,cases_name,end_name):
    s=read(name)
    s=sub(r"\b(B|Z|K|S|lambda)_(\+|-|[A-Za-z]|delta|[0-9]+)\(",r"\1_(\2) (",s)
    s=s.replace("op(\"ord\")_p(q)","op(\"ord\")_(p) (q)").replace("ord_p(q)","op(\"ord\")_(p) (q)")
    s=s.replace("Z_q'(t)","Z_(q)' (t)")
    s=s.replace("U_{u,w,q}","U_(u,w,q)").replace("V_{u,d}","V_(u,d)")
    s=s.replace("sum_rho^(T)","sum_(rho : abs(op(\"Im\") rho)<=T)")
    write(name,s)

