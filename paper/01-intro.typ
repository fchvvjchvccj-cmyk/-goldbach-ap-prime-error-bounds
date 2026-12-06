#set document(title: "小奇模数下素数幂分布的显式误差界", author: "fchvvjchvccj-cmyk", keywords: ("算术级数中的素数", "切比雪夫函数", "狄利克雷特征", "显式估计", "区间算术"))
#set page(paper: "a4", margin: (x: 28mm, top: 25mm, bottom: 25mm), numbering: "1", number-align: center + bottom)
#set text(font: ("Libertinus Serif", "Noto Serif SC"), lang: "zh", region: "cn", size: 12.6pt)
#set par(justify: true, leading: 0.85em, spacing: 0.69em, first-line-indent: 2em)
#set heading(numbering: "1.1")
#show heading.where(level: 1): set text(font: ("Libertinus Serif", "Noto Sans SC"), size: 15pt, weight: 650)
#show heading.where(level: 1): set block(above: 1.2em, below: 0.78em)
#show heading.where(level: 2): set text(font: ("Libertinus Serif", "Noto Sans SC"), size: 12.2pt, weight: 650)
#show heading.where(level: 2): set block(above: 0.93em, below: 0.56em)
#set math.equation(numbering: "(1)", supplement: none)
#show ref: it => {
  let el = it.element
  if el != none and el.func() == math.equation {
    link(el.location(), numbering(el.numbering, ..counter(math.equation).at(el.location())))
  } else { it }
}
#show math.equation.where(block: true): set block(above: 0.79em, below: 0.79em)
#show figure.where(kind: table): set figure.caption(position: top)
#show figure.caption: set text(size: 10.8pt)
#let statement(title, body) = block(above: 0.82em, below: 0.73em)[
  #set par(first-line-indent: 0pt)
  #strong(title) #h(0.48em) #body
]
#let pstart = [#emph[证明]#h(0.7em)]
#let qed = box(inset: (left: 0.35em))[□]
#let reference-link-text(body) = text(fill: rgb("#174e86"), underline(body))
#let cref(n) = link(label("bib-" + str(n)), reference-link-text("[" + str(n) + "]"))
#let numeral-table(columns, header, ..cells) = {
  set text(size: 10.7pt)
  table(
    columns: columns, align: center + horizon, inset: (x: 5pt, y: 5.2pt), stroke: none,
    table.hline(stroke: 0.7pt),
    table.header(..header),
    table.hline(stroke: 0.45pt),
    ..cells,
    table.hline(stroke: 0.7pt),
  )
}
#let bib(n, url, item) = [
  #block(above: 0.42em, below: 0.46em, breakable: false)[
    #set par(first-line-indent: 0pt, hanging-indent: 1.7em, leading: 0.58em)
    #link(url)[#box(width: 1.7em)[\[#n\]]#item]
  ]#label("bib-" + str(n))
]

#align(center)[
  #set par(first-line-indent: 0pt, leading: 4.5pt)
  #text(font: ("Libertinus Serif", "Noto Sans SC"), size: 21pt, weight: 690)[小奇模数下素数幂分布的显式误差界]#linebreak()
  #text(size: 11.8pt, "fchvvjchvccj-cmyk")
]
#v(0.34em)
#block[
  #set text(size: 11.5pt)
  #set par(first-line-indent: 0pt, leading: 0.70em)
  *摘　要*　本文证明小奇模数下算术级数中素数幂分布的五条显式误差界。记 $E(x;q,a)=psi(x;q,a)-x/phi(q)$。首先由 Bennett、Martin、O’Bryant 和 Rechnitzer 的定理 1.9，得到奇数 $5<q<=100$、既约类 $a$ 在 $1<=x<=10^13$ 上的统一界 $abs(E(x;q,a))<=1.745 sqrt(x)$。该界直接推出两个相邻区间上的 $4 sqrt(x)$ 估计。对 $x>=10^12$，结合狄利克雷 $L$ 函数的零点结论和独立的补集估计，进一步得到奇合数模数 $q<=105$ 的 $x/(3360 log x)$ 界，以及 $q=9,25,27,49$ 的 $x/(3360 log x)-log x$ 界。证明逐段给出所用估计，保留所有区间端点和互素条件。

  *关键词*　算术级数中的素数，冯·芒戈尔特函数，狄利克雷特征，显式估计，区间算术

  *MSC 2020*　11N13，11M26，11Y35
]

= 引言与主要结论

对固定的正整数 $q$，素数在模 $q$ 的既约剩余类中渐近均匀分布。在需要指定数值端点的应用中，误差项的常数与其适用的模数和区间同样重要。Ramaré 和 Rumely 处理了若干小模数的这类显式问题。Bennett、Martin、O’Bryant 和 Rechnitzer 将有限区间的估计扩展至更多模数，并给出无界区间上的显式估计。本文先给出统一的有限区间界，再以它为共同输入推导另外四条估计。有限区间里的两个推论只需限制参数范围。两个无界区间的结论还须分别控制有限区间以外的参数。#cref(1)#cref(2)

记 $phi(q)$ 为欧拉函数，$a$ 为满足 $0 <= a < q$ 和 $gcd(a,q)=1$ 的整数。对实数 $x >= 1$，定义
$ Lambda(n) = cases(log p & "若" n=p^k ", " p "为素数且" k>=1, 0 & "其余情形"), $
其中求和只需考虑正整数 $n$。如需从 $0$ 起求和，约定 $Lambda(0)=0$。设
$ psi(x;q,a) = sum_(1 <= n <= x,\, n equiv a (mod q)) Lambda(n), quad E(x;q,a)=psi(x;q,a)-frac(x,phi(q)). $ <e-def>
以下 $log$ 均指自然对数。除明确说明为实变量的估计外，主要结论取 $x$ 为整数。后文另用 $B_(d) (x)=x/(d log x)$ 表示 $x>1$ 时的对数型上界。

#statement([定理 1.1（有限区间）], [
设 $q$ 为奇整数且 $5 < q <= 100$。对每个既约剩余类和 $1 <= x <= 10^13$，有
$ abs(E(x;q,a)) <= 1.745 sqrt(x). $ <e-uniform>
])

#statement([推论 1.2（含右端点的前一段）], [
设 $q$ 为奇合数且 $3 <= q <= 52$。对每个既约剩余类及 $10^10<=x<=10^11$，有
$ abs(E(x;q,a))<=4 sqrt(x). $
])

#statement([推论 1.3（与之相接的后一段）], [
在同一组模数和既约类条件下，对 $10^11<x<=10^12$，同样有
$ abs(E(x;q,a))<=4 sqrt(x). $
])

无界区间的证明使用如下狄利克雷零点定理，记为 (G)。对每一个原始狄利克雷特征 $chi$，包括导子为 $1$ 的情形，$L(s,chi)$ 的所有非平凡零点均满足 $Re s=1/2$。第 4 节给出此结果的出处及其在补集估计中的用法。

#statement([定理 1.4（奇素数幂模数）], [
若 $q$ 是满足 $3 <= q <= 51$ 的奇合数素数幂，则对每个既约剩余类和所有 $x >= 10^12$，成立
$ abs(E(x;q,a)) <= B_(3360) (x) - log x. $ <e-power>
])

#statement([定理 1.5（奇合数模数）], [
若 $q$ 是满足 $3 <= q <= 105$ 的奇合数，则对每个既约剩余类和所有 $x >= 10^12$，成立
$ abs(E(x;q,a)) <= B_(3360) (x). $ <e-general>
])

表 1 汇集五条结论的参数范围。前两条推论共享定理 1.1 的统一界。定理 1.4 和定理 1.5 也在有限区间内使用定理 1.1，第 4 至第 6 节给出其余参数的补集估计。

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

= 有限区间的平方根型估计

== Bennett 等人的定理及其适用条件

设 $X_2(q)$ 为 Bennett 等人式 (1.18) 的截断点。其定理 1.9 对 $1 <= q <= 10^5$、$gcd(a,q)=1$ 和 $1 <= X <= X_2(q)$，给出
$ sup_(1 <= y <= X) abs(psi(y;q,a)-frac(y,phi(q))) <= 1.745 sqrt(X). $ <e-bmor>
这里以一致上界的形式写出原定理，即对范围内每个 $y$ 都成立。对奇数 $5 < q <= 100$，奇性给出 $q equiv.not 2 (mod 4)$，故 $X_2(q)=10^13$。于是对每个 $x$ 取 $X=y=x$，便得 @e-uniform。特别地，$x=1$ 和 $x=10^13$ 都在允许的闭区间内。#cref(1)

两处定义可逐项对应。Bennett 等人的式 (1.5) 在 $p^k<=x$ 和 $p^k equiv a (mod q)$ 时加上 $log p$。在 @e-def 中，每个具有非零权重的 $n$ 都有唯一的素数底数及正整数指数，故恰对应这个加项。对于整数 $N$，用 $0,1,dots,N$ 为求和指标也给出同一值，因为 $Lambda(0)=Lambda(1)=0$。若 $N$ 恰为该剩余类中的素数幂，权重 $log p$ 已计在 $psi(N;q,a)$ 内。#cref(1)

条件 $gcd(a,q)=1$ 全程保留。若 $a$ 是非既约类，则存在素数 $p$ 同时整除 $q$ 和 $a$。同余式迫使每个被计入的正整数都被 $p$ 整除，只有底数为 $p$ 的素数幂可能贡献权重，故 $psi(x;q,a)<=log x$。因此，对固定 $q$ 的非既约类，主项 $x/phi(q)$ 与实际计数的差可达线性量级。既约性在 @e-bmor 以及后文的特征正交展开中都不可省略。

定理 1.9 还给出 $theta(x;q,a)$ 和 $pi(x;q,a)$ 的相应估计。本文的系数 $1.745$ 来自其中的 $psi$ 估计。由于求和包含全部正次素数幂，直接把 $psi$ 换成只计算素数的 $theta$ 会改变误差项。表 1 的五项结论均使用 @e-def。#cref(1)

== 推论 1.2 和推论 1.3 的证明

#pstart 设 $q$ 满足两个推论共同的奇合数模数条件。若 $q<=5$，则 $q in {3,4,5}$。其中 $3$、$5$ 为素数，$4$ 为偶数，故 $q>5$。再由 $q<=52<=100$，可对该模数使用定理 1.1。两个区间均包含在 $[1,10^13]$ 内，故
$ abs(E(x;q,a)) <= 1.745 sqrt(x) <= 4 sqrt(x). $ <e-four>
最后一步使用 $sqrt(x)>=0$。推论 1.2 包含 $x=10^11$，推论 1.3 的区间从其右侧开始。因此二者合并恰为 $[10^10,10^12]$。对整数 $x$，后一段的第一个取值是 $10^11+1$。#qed

在该联合区间上，@e-uniform 保留了更小的常数。对每个固定的 $x$，从 $4 sqrt(x)$ 改用 $1.745 sqrt(x)$，使误差上界减少 $2.255 sqrt(x)$。以下用同样的逐点比较处理 $x/(3360 log x)$，但还需同时控制一个加性项。


