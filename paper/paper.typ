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
$ psi(x;q,a) = sum_(1 <= n <= x, thin  n equiv a (mod q)) Lambda(n), quad E(x;q,a)=psi(x;q,a)-frac(x,phi(q)). $ <e-def>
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

无界区间的证明使用如下狄利克雷零点定理，记为 (G)。对每一个原始狄利克雷特征 $chi$，包括导子为 $1$ 的情形，$L(s,chi)$ 的所有非平凡零点均满足 $op("Re") s=1/2$。第 4 节给出此结果的出处及其在补集估计中的用法。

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




= 从平方根界到对数型估计

== 对数项的显式余量

#statement([引理 3.1], [
对每个实数 $x >= 10^12$，成立
$ 1.745 sqrt(x) <= 10.7 sqrt(x) <= B_(3361) (x) <= B_(3360) (x)-log x. $ <e-budget>
])

#pstart 对正整数 $k$ 和 $x>1$，直接微分得
$ frac(d,d x) frac((log x)^k,sqrt(x))
  = x^(-3/2) (log x)^(k-1) (k-frac(log x,2)). $ <e-derivative>
故当 $log x>=2k$ 时，函数 $(log x)^k/sqrt(x)$ 单调不增。取 $k=1$ 并用 $log 10 < 2.31$，得到
$ 36000 frac(log x,sqrt(x))
  <= 36000 frac(12 log 10,10^6)
  < frac(36000 dot 27.72,10^6) < 1. $ <e-capacity>
上式所需的对数上下界可用附录的有理级数得到。现在，$10.7 dot 3361=35962.7<36000$，故 @e-capacity 给出 $10.7 sqrt(x)<=B_(3361) (x)$。

一般地，若 $D>3360$，则
$ B_(3360) (x)-B_(D) (x) = frac((D-3360)x,3360 D log x). $ <e-difference>
取 $D=3361$，所需的 $B_(3360) (x)-B_(3361) (x)>=log x$ 等价于
$ x >= 11292960 (log x)^2. $
这由 @e-capacity 及 $36000^2>11292960$ 得到。最左侧不等式由数值比较直接成立。#qed

引理 3.1 有两个用途。其一，定理 1.1 给出的 $1.745 sqrt(x)$ 在它适用且 $x>=10^12$ 的范围内严格小于两条目标上界。其二，从 $3360$ 改为 $3361$ 留出的差值可以覆盖 $log x$。因此，若补集估计只给出 $B_(3360) (x)$，可用于定理 1.5，而定理 1.4 仍需证明更强的 $B_(3361) (x)$ 或另行给出同等的余量。

另一种等价写法是除以 $sqrt(x)$。对固定 $d$，函数
$ frac(B_(d) (x),sqrt(x))=frac(sqrt(x),d log x) $ <e-bd-scaled>
在 $x>e^2$ 上递增。将一个较长的区间拆成若干闭区间后，可在每段左端下估 @e-bd-scaled，并用左右端的单向界控制归一化误差。这是第 5 节逐段比较常数所用的原则。

== 模 49 的左端点

取 $x=10^12$、$q=49$，此时 $phi(49)=42$。表 2 列出几条确实适用于该点的上界，并与定理 1.4 的目标比较。一般显式公式的界见引理 4.3。Ramaré 和 Rumely 在表 1 给出的常数按 $x/phi(q)$ 归一化，因此此处的右端是 $0.017015x/42$。差值列以相同单位表示。#cref(2)#cref(6)

#figure(
  numeral-table((2.40fr, 1.25fr, 1.25fr),
    ([右端表达式], [$x=10^12$ 时的数值], [上界减目标]),
    [目标 $B_(3360) (x)-log x$], [10 771 164.877], [0],
    [有限区间 $1.745 sqrt(x)$ 界], [1 745 000.000], [−9 026 164.877],
    [引理 4.3 的一般显式估计], [70 161 536.345], [59 390 371.469],
    [Ramaré–Rumely 的 $0.017015x/42$ 界], [405 119 047.619], [394 347 882.743],
  ),
  caption: [模 49 在 $x=10^12$ 处的误差预算],
)

这里的差值比较的是上界。某条上界超出目标，只说明该上界本身不足以推出目标。有限区间界在这个端点给出九百多万的余量，而全段适用性来自 @e-budget。把 $x=10^12$ 的数值替换为任意更大的 $x$ 时，还需先检查相应估计的适用范围。

= 补集估计所用的解析输入

== 零点条件与狄利克雷特征

本节写出补集证明所用的解析输入。(G) 是狄利克雷 $L$ 函数的广义黎曼假设所断言的零点结论。本文把这项结论单独列出，是为了精确说明高区间估计的依赖。Alpöge 在 2026 年 11 月 20 日公布了该零点结论的证明，Sutherland 的独立复核涵盖其狄利克雷 $L$ 函数表述。以下引用该结论时仍保留 (G) 的标记，以便直接核对每条估计所需的输入。#cref(3)#cref(4)

若 $chi$ 由 $chi^*$ 诱导，则两者的 $L$ 函数只相差有限个形如 $1-chi^*(p)p^(-s)$ 的欧拉因子。这些因子在 $op("Re") s>0$ 不为零，因为 $abs(chi^*(p)p^(-s))<1$。因此可先对原始特征引用 (G)，再把零点条件转用于非原始特征。导子为 $1$ 的原始特征对应黎曼 $zeta$ 函数。处理其显式公式时，$s=1$ 的极点贡献主项。

令 $chi$ 遍历模 $q$ 的狄利克雷特征，记其原始诱导特征为 $chi^*$，导子为 $f_chi$。由特征正交性，对每个 $gcd(a,q)=1$，
$ 1_(n equiv a (mod q)) = frac(1,phi(q)) sum_(chi (mod q)) overline(chi(a)) chi(n). $ <e-char>
当 $n$ 为非单位时，两边都为零。当 $n$ 为单位时，右端是有限群 $(frac(bb(Z),q bb(Z)))^times$ 的全体特征在 $n a^(-1)$ 处的平均。由此可在每个既约类上使用同一个由全体特征估计得到的误差上界。

记平均对数导子为 $A_q$。令 $b(f)$ 为模 $f$ 的原始特征数，约定 $b(1)=1$。每个导子 $f$ 整除 $q$，每个模 $f$ 的原始特征恰好诱导一个模 $q$ 的特征。因此 $sum_(f divides q)b(f)=phi(q)$，由莫比乌斯反演，
$ b(f) = sum_(m divides f) mu(f/m) phi(m), quad
  A_q = frac(1,phi(q)) sum_(f divides q) b(f) log f. $ <e-conductor>
这里 $mu$ 是莫比乌斯函数。特别地 $A_q>=0$，这在后面估计二次式时有用。

== 平滑区间与零点和

设 $v=phi(q)$，取 $delta=4v/sqrt(x)$，并记 $ell=log(2/delta)$。给定 $y>0$，以狄利克雷特征展开
$ S_(delta) (y;q,a)=frac(1,delta^2) integral_(-delta/2)^(delta/2)
  integral_(-delta/2)^(delta/2) psi(y e^(u+w);q,a) dif u dif w. $ <e-smoothing>
该平滑相当于在 $log(n/y)$ 上使用分段二次权。由于 $Lambda(n)>=0$，$psi$ 单调不减。因此
$ S_(delta) (x e^(-delta);q,a) <= psi(x;q,a) <= S_(delta) (x e^delta;q,a). $ <e-compare-smooth>
为看清积分的边界作用，可令 $r=log(n/y)$。在正方形 $[-delta/2,delta/2]^2$ 中，满足 $u+w>=r$ 的面积比例即第 $n$ 项的权。若 $r<=-delta$，面积比例为 $1$。若 $r>=delta$，比例为 $0$。对于中间两段，裁去或保留的是一个直角等腰三角形，故该权为
$ W_(delta) (r)=cases(
  1 & r<=-delta,
  1-frac((r+delta)^2,2delta^2) & -delta<r<=0,
  frac((delta-r)^2,2delta^2) & 0<r<delta,
  0 & r>=delta).
$
该权非负，因而 @e-compare-smooth 对恰好出现跳点的 $x$ 也适用。主项经平滑后为 $frac(y K_(delta) (1),v)$，其中
$ K_(delta) (s) = (frac(e^(delta s/2)-e^(-delta s/2),delta s))^2. $ <e-kernel>
这直接来自对 $e^(u+w)$ 积分。对于 Mellin 显式公式的零点项，同样的平均把 $y^rho/rho$ 变成 $frac(y^rho K_(delta) (rho),rho)$。

为写出零点和的界，对每个 $p divides q$，以 $q_p=q/p^(op("ord")_(p) (q))$ 表示去掉全部 $p$ 因子后所得的整数。令
$ C(p)=frac(1.227,1.31p-1)+frac(0.573,p^3-1)+frac(2.684,p^8-1), $
$ P_q=frac(1,v) sum_(p divides q) max(phi(q_p)-2,0) log(p) C(p), $ <e-pole>
其中两式中的 $p$ 为素数。定义二次式
$ Z_(q) (t)= frac(t^2,2 pi)+frac(A_q t,pi)-0.4865t
        +0.6280 A_q-0.7286+frac(6.688676,v)+P_q. $ <e-z>
式 @e-pole 是导子与模数不同时产生的修正。对素数幂模数，$q_p=1$，故 $P_q=0$。

采用文献 #cref(5) 的平滑截断公式及加权零点和估计。记 $T=x^2$，对每个 $chi$，以 $sum_(rho : abs(op("Im") rho)<=T)$ 表示其原始诱导特征的非平凡零点中 $abs(op("Im") rho)<=T$ 的求和，计重数。

设 $q$ 是满足 $3<=q<=99$、不同素因子个数不超过两个的奇数。当 $x>=9 dot 10^12$、$x e^(-delta)<=y<=x e^delta$ 时，所用的两个量化结果为
$ abs(S_(delta) (y;q,a)-frac(y K_(delta) (1),v))
   <= frac(sqrt(y),v) sum_(chi (mod q)) sum_(rho : abs(op("Im") rho)<=T) frac(abs(K_(delta) (rho)),abs(rho))
      +50.15+7 log x, $ <e-sm-explicit>
$ frac(1,v) sum_(chi (mod q)) sum_(rho : abs(op("Im") rho)<=T) frac(abs(K_(delta) (rho)),abs(rho))
   <= (1+frac(delta^2,8)) Z_(q) (ell). $ <e-zero-sum>

第一式中，(G) 给出 $abs(y^rho)=sqrt(y)$。主特征的极点产生 $frac(y K_(delta) (1),v)$。每个非原始特征与其诱导它的原始特征的差来自至多两个素数底数，故可用 $2(log x+2delta)$ 控制。第二式对所有特征求平均，导子项归入 @e-conductor，缺失的欧拉因子归入 @e-pole。两式所用的参数条件在 $x>=9 dot 10^12$ 时可直接核对。此时 $sqrt(x)>=3000000$、$0<delta<=0.01$、$2/delta>=10^4$，且 $T>=10^12$、$T>= (7/5)(2/delta)$。截断余项中含 $delta^2 T^2 = (4v)^2 x^3$ 的分母，采用这些界便可沿用同一余项常数。#cref(5)#cref(6)

#statement([引理 4.1（中段平滑估计）], [
在 (G) 下，对上述 $q,a,x$，有
$ frac(abs(E(x;q,a)),sqrt(x)) <=
    (1+0.55delta) Z_(q) (ell) + frac(50.15+7 log x,sqrt(x))
    +4(1+1.2delta). $ <e-mid>
])

#pstart 由 @e-zero-sum 可知 $Z_(q) (ell)>=0$。当 $0<delta<=0.01$ 时，由指数函数的级数得
$ 1 <= K_(delta) (1) <= 1+delta^2/8, quad
  e^(delta/2)(1+delta^2/8) <= 1+0.55delta. $ <e-smooth-num>
为核对第一项上界，利用恒等式
$ K_(delta) (1)=frac(2(cosh delta-1),delta^2)
     =1+frac(delta^2,12)+frac(delta^4,360)+dots. $
从 $delta^2/12$ 起，相邻项之比至多为 $delta^2/30$。求和即得 $K_(delta) (1)-1<=delta^2/8$，再乘上 $e^(delta/2)<=1+delta/2+delta^2/4$ 可得 @e-smooth-num 的后一式。对上端 $y=x e^delta$，用 $e^delta<=1+delta+delta^2$ 可得
$ e^delta K_(delta) (1)-1 <= delta(1+1.2delta). $
对下端则用 $K_(delta) (1)>=1$ 和 $e^(-delta)>=1-delta$，得 $1-e^(-delta)K_(delta) (1)<=delta$。据此，把 @e-sm-explicit 与 @e-zero-sum 用于 @e-compare-smooth 两侧，并利用 $x delta/v=4 sqrt(x)$，即得 @e-mid。#qed

== 素数幂模数的导子平均

#statement([引理 4.2], [
若 $q=p^m$，其中 $p$ 为奇素数且 $m>=1$，则
$ A_(p^m)=(m-frac(1,p-1)) log p, quad P_(p^m)=0. $ <e-prime-cond>
])

#pstart 令 $r_chi$ 为使 $f_chi=p^(r_chi)$ 的整数。导子指数小于 $j$ 的特征恰好从模 $p^(j-1)$ 诱导，因此这些特征有 $phi(p^(j-1))$ 个。对 $1<=j<=m$ 求和，
$ sum_chi r_chi = sum_(j=1)^m (phi(p^m)-phi(p^(j-1)))
   = m phi(p^m)-p^(m-1). $
除以 $phi(p^m)$ 再乘 $log p$ 即得所求。$P_(p^m)=0$ 由 @e-pole 得到。#qed

== 无上界区间的显式公式

#statement([引理 4.3（一般对数多项式界）], [
在 (G) 下，设 $q>=3$、$gcd(a,q)=1$ 及实数 $x>=100$，则
$ abs(E(x;q,a)) <= sqrt(x) (
     frac((log x)^2,8 pi)+frac(log q log x,2 pi)+frac(3 log x,4)+frac(log q,2)). $ <e-tail>
])
该引理由狄利克雷特征的显式公式和相应零点和界得到。这里引用其中的完整 $psi$ 估计。它适用于所有足够大的 $x$，其归一化形式只含 $(log x)^k/sqrt(x)$，便于借 @e-derivative 推进到无穷。#cref(6)



= 模数不超过 99 的补集估计

== 中间区间的端点比较

设 $q$ 为 $3<=q<=99$ 的奇合数。由于三个最小的不同奇素数的乘积为 $3 dot 5 dot 7=105$，$q$ 至多有两个不同的素因子，故可应用引理 4.1。列出不超过 $sqrt(99)$ 的奇素数 $3,5,7$ 的奇合数倍数并去重，可将这组模数写成
$ Q = & brace.l 9,15,21,25,27,33,35,39,45,49,51,55,57, \
       & 63,65,69,75,77,81,85,87,91,93,95,99 brace.r. $ <e-qset>
记 $X_*=110 dot 10^12$。在 $[10^13,X_*]$ 上选择九个相邻分点
$ (10,10.4,11,12,14,18,26,45,110) dot 10^12. $ <e-eight>
端点选择来自文献 #cref(5) 的分段方法。以下用独立的有理数区间计算将目标分母取为 $3361$。

设 $[u,w]$ 为其中一段，$s_-=floor(sqrt(u))$、$s_+=floor(sqrt(w))+1$。写 $M=10^6$、$c=4phi(q)$，以整数 $lambda_(-) (n),lambda_(+) (n)$ 包围 $M log n$。具体求法见附录。若
$ H = lambda_(+) (2s_+)-lambda_(-) (c), $
则 $ell<=H/M$。在引理 4.1 的范围内，$ell>=log(10^4)>9$。又因为 $A_q>=0$，有
$ frac(d,d t) Z_(q) (t)=frac(t+A_q,pi)-0.4865>0 quad (t>=9). $
故应将二次式作为一个整体在 $H/M$ 上估，包括其中带负号的一次项。逐项用同一个右端代入负项而缺少这一单调性，会使上界的方向失去依据。

设 $A^+,P^+$ 分别为 $M A_q,M P_q$ 的整数上界。令 $v=phi(q)$ 并定义
$ Z^+ &= ceil(frac(159156 H^2+318311 A^+ H,M^2)) +
  ceil(frac(628000 A^+,M)) + ceil(frac(6688676,v)) \
  &quad +P^+-floor(frac(486500 H,M))-728600. $ <e-zint>
从 $M/(2pi)<159156$ 与 $M/pi<318311$ 可知 $M Z_(q) (ell)<=Z^+$。整数 $159156$ 和 $318311$ 分别控制二次项与交叉项。具体地，$M Z_(q) (H/M)$ 的对应部分为 $H^2/(2pi M)$ 与 $(M A_q)H/(pi M)$，它们的和至多为 @e-zint 中第一个向上取整的分数。在这一式中，上界项向上取整，被扣除的正量向下取整。零点和的非负性给出 $Z^+>=0$，于是乘上 $1+0.55delta$ 时可以用 $delta<=c/s_-$。定义
$ U_(u,w,q) &=
  Z^++ceil(frac(55c Z^+,100 s_-))+ceil(frac(50150000+7 lambda_(+) (w),s_-)) \
  &quad+4000000+ceil(frac(4800000c,s_-)). $ <e-upper-int>
由 @e-mid 可知，对于段内的每个 $x$，$M abs(E(x;q,a))/sqrt(x)<=U_(u,w,q)$。另一方面，由 @e-bd-scaled 的单调性，
$ V_(u,d)=floor(frac(M^2 s_-,d lambda_(+) (u)))
   <= M frac(B_(d) (x),sqrt(x)) quad (u<=x<=w). $ <e-lower-int>
因此整数比较 $U_(u,w,q)<=V_(u,d)$ 一旦成立，即控制整个闭区间上的所有既约类。每次比较只涉及该段的端点和模数。

下面说明两个导子上界的计算。由 @e-conductor，$A^+=ceil(frac(sum_(f divides q) b(f)lambda_(+) (f),v))$。设 $C_(1) (p),C_(2) (p),C_(3) (p)$ 为 @e-pole 中 $C(p)$ 的三项，令 $C_M(p)=sum_(j=1)^3 ceil(M C_(j) (p))$。则
$ P^+=ceil(frac(sum_(p divides q) max(phi(q_p)-2,0) lambda_(+) (p) C_M(p),v M)). $ <e-pint>
在两式中，$b(f)$、$phi(q_p)-2$ 的正部与 $C_(j) (p)$ 均非负。这样可用纯整数与有理数完成两侧的界定。

#figure(
  numeral-table((1.20fr, 1.24fr, 0.60fr),
    ([区间，单位 $10^12$], [$min_(q in Q)(V_(u,3361)-U_(u,w,q))$], [达到最小值的 $q$]),
    [$[10,10.4]$], [660 899], [9],
    [$[10.4,11]$], [1 128 648], [9],
    [$[11,12]$], [1 802 170], [9],
    [$[12,14]$], [2 851 890], [9],
    [$[14,18]$], [4 892 494], [9],
    [$[18,26]$], [8 713 310], [9],
    [$[26,45]$], [15 315 921], [9],
    [$[45,110]$], [27 757 062], [9],
  ),
  caption: [公共分段上归一化整数比较的最小余量],
)

表 3 的每行取 25 个模数的最小值，合计进行 200 次比较。以第一段的模 $9$ 为例，式 @e-prime-cond 给出 $A_9=3 log(3)/2$，$P_9=0$。取 $u=10^13$、$w=1.04 dot 10^13$，按 @e-zint 至 @e-lower-int 计算，预算与误差上界相差 $660899$ 个整数单位。全表余量为正，故在 $10^13<=x<=X_*$ 上对这些模数都得到 $B_(3361) (x)$。

== 无上界区间

在引理 4.3 中写 $t=log x$ 并除以 $B_(3361) (x)$，得到
$ frac(abs(E(x;q,a)),B_(3361) (x)) <=
   frac(3361,sqrt(x)) (frac(t^3,8 pi)+
       (frac(log q,2 pi)+frac(3,4))t^2+frac(log q,2)t). $ <e-tail-ratio>
对 $q<=99$，有 $log q<4.596$。又 $32.331<log X_*<32.332$ 和 $sqrt(X_*)>=10488088$。由于 @e-derivative 适用于 $k=1,2,3$，可分别把 @e-tail-ratio 中的 $t^k/sqrt(x)$ 上界化为 $t_*^k/sqrt(X_*)$，其中 $t_*=log X_*$。取 $t_+=32.332$、$pi_-=3.141592$。所得有理数上界为
$ frac(3361,10488088)
  (frac(t_+^3,8 pi_-)+
     (frac(4.596,2 pi_-)+frac(3,4)) t_+^2+2.298 t_+)
  < 0.952. $
比较在 $x=X_*$ 生效，此后保持成立。结合第 5.1 节可得以下结论。

#statement([命题 5.1], [
在 (G) 下，若 $q in Q$、$gcd(a,q)=1$ 且 $x>=10^13$，则 $abs(E(x;q,a))<=B_(3361) (x)$。
])

== 四个素数幂的交接点

对定理 1.4，奇性排除底数 $2$，合数条件要求指数至少为 $2$。由 $q<=51$，底数只能是 $3,5,7$。在该范围内的幂恰为 $9,25,27,49$。它们分别有 $6,20,18,42$ 个既约剩余类。

利用引理 4.1 在 $x>=9 dot 10^12$ 即适用，可为这四个模数分别将补集估计向左延伸。表 4 列出起点 $T_q$ 和两个内部分点。三个闭区间彼此相接，共同覆盖 $[T_q,10^13]$。对每段取 $d=3361$，仍用 @e-upper-int 和 @e-lower-int 比较。

#figure(
  numeral-table((0.55fr, 0.63fr, 0.84fr, 0.84fr, 0.84fr, 1.40fr),
    ([$q$], [$phi(q)$], [$T_q$], [第二段起点], [第三段起点], [三个区间的最小余量]),
    [9], [6], [9.43], [9.46], [9.68], [1 164],
    [25], [20], [9.09], [9.14], [9.50], [322],
    [27], [18], [9.21], [9.24], [9.45], [820],
    [49], [42], [9.04], [9.08], [9.36], [832],
  ),
  caption: [素数幂模数的近端分段和整数余量。各分点单位为 $10^12$],
)

以表 4 的模 $49$ 首段为例。由 @e-prime-cond，$A_49=(11/6) log 7$ 且 $P_49=0$。当 $u=9.04 dot 10^12$、$w=9.08 dot 10^12$ 时，$v=42$、$s_-=3006659$、$s_+=3013304$。按附录 A.1 的单向舍入，依次得到
$ lambda_(+) (u)=29832681, quad lambda_(+) (w)=29837096, $
$ H=10487732, quad A^+=3567503, quad Z^+=25984347. $
代入 @e-upper-int 和 @e-lower-int，得到 $U_(u,w,49)=29985502$、$V_(u,3361)=29986334$。所得余量 $832$ 对 $[u,w]$ 上每个实数都有效，其单位为归一化误差的百万分之一。上述计算由同一组端点上界和下界完成，在这里采取更密的分段以保留正余量。

这些比较连同命题 5.1 表明，对每个 $q in {9,25,27,49}$ 和每个既约类，在 $x>=T_q$ 上均有 $abs(E(x;q,a))<=B_(3361) (x)$。例如 $q=25$ 的三个区间所给的整数余量依次为 $330,322,445974$，最小值落在第二段。采用闭区间保证 $T_q$ 以及两个内部分点本身都包含在这个推导中。

= 两条无界区间估计的证明

== 奇素数幂模数

#pstart 固定一个允许的 $q$ 及既约类 $a$。按表 4 中的 $T_q$ 分两段。若 $10^12<=x<T_q$，则 $q in {9,25,27,49}$，并且 $T_q<=10^13$。因此定理 1.1 适用，结合引理 3.1 可得
$ abs(E(x;q,a)) <= 1.745 sqrt(x) <= B_(3360) (x)-log x. $
若 $x>=T_q$，第 5 节给出 $abs(E(x;q,a))<=B_(3361) (x)$，再用引理 3.1 的最后一步得到同一结论。两区间并为 $[10^12,+infinity)$，且 $x=T_q$ 属于第二段。推导对按欧拉函数计数的全部 86 个既约类成立，因此得到定理 1.4。#qed

由于定理 1.1 包含至 $10^13$ 的整个闭区间，另可统一以 $10^13$ 为交接点，并使用命题 5.1 处理右半轴。按模数调整 $T_q$ 说明只需用定理 1.1 覆盖四个更短的低区间。两种交接方式均保留目标右端的减项。

== 模 105 的独立补集

若 $100<q<=105$，奇数候选仅为 $101,103,105$。前两者均为素数，从而奇合数只能为 $105=3 dot 5 dot 7$，共有 $phi(105)=48$ 个既约类。该模数在 Bennett 等人定理 1.9 的截断点是 $10^11$。因此，定理 1.5 所要求的 $[10^12,+infinity)$ 必须由单独的补集估计覆盖。#cref(1)#cref(7)

记 $X_105=2.9 dot 10^13$。所引用的模 $105$ 估计在 $x>=X_105$ 的解析部分与低于 $X_105$ 的有限计算部分接合。解析部分先以 $2.9 dot 10^13$、$3.444 dot 10^13$、$1.099 dot 10^14$ 和 $2 dot 10^14$ 划分三个相邻闭区间，在各区间用该模数的平滑界验证 $B_(3360) (x)$。当 $x>=2 dot 10^14$ 时，接上一般显式公式。后一步也可直接由 @e-tail-ratio 把 $3361$ 改成 $3360$，用 $log 105<4.655$、$log(2 dot 10^14)<32.93$ 和 $sqrt(2 dot 10^14)>=14142135$，所得上界小于 $0.75$，随 $x$ 继续下降。#cref(6)#cref(7)

对于有限部分，文献 #cref(7) 使用 $55171$ 个整数节点 $x_i$，其对数分箱刻度为 $(3621653+8i)/2^17$，其中 $0<=i<=55170$。节点从 $10^12$ 之前开始，经过 $X_105$，且都至多为 $3.1 dot 10^13$。该文献给出的节点证书包括两项不等式
$ x_(i+1) <= (1+frac(1,16380))x_i, quad
  abs(E(x_i;105,a)) <= frac(x_i,122000). $ <e-105nodes>
第二项逐一覆盖 $48$ 个既约类，节点与类共形成 $2648208$ 对。原计算将对数分箱中的乘积按模 $105$ 的剩余类分组，对交错加权和取有理上下界，再同每个节点的允许误差比较。附录 A.4 给出该计数的截断恒等式。这里引用完整节点证书，并证明它如何控制节点之间的每个整数。#cref(7)

设 $u=x_i<=x<=x_(i+1)=w$，且 $eta=1/16380$。由 $psi$ 的单调性，
$ E(u;105,a)-frac(x-u,48) <= E(x;105,a)
    <= E(w;105,a)+frac(w-x,48). $ <e-mono-105>
于是 @e-105nodes 给出
$ abs(E(x;105,a))<=
   frac(w,122000)+frac(w-u,48)
   <= x (frac(1+eta,122000)+frac(eta,48)). $
括号中的有理数小于 $9.47 dot 10^(-6)$。同时 $log x<31.1$，而 $1/(3360 dot 31.1)>9.56 dot 10^(-6)$。这就推出 $abs(E(x;105,a))<=B_(3360) (x)$。最后一个节点越过 $X_105$，故低段与解析段的并覆盖整个 $x>=10^12$，并在 $X_105$ 附近有重叠。

== 不超过 105 的奇合数模数

#pstart 固定定理 1.5 允许的一组 $q,a,x$。若 $q<=100$ 且 $10^12<=x<=10^13$，奇合数条件给出 $q>5$，可以使用定理 1.1。引理 3.1 给出
$ abs(E(x;q,a))<=1.745 sqrt(x)<=B_(3360) (x). $
若 $q<=100$ 且 $x>10^13$，奇性给出 $q<=99$。应用命题 5.1，再由 $B_(3361) (x)<=B_(3360) (x)$ 得到目标。若 $100<q<=105$，则 $q=105$，上一小节的结果适用。这里 $x=10^13$ 且 $q<=100$ 落在第一个分支，$q=105$ 则全部由第三个分支处理。三个分支穷尽所需参数，故定理 1.5 成立。#qed



= 结论

统一的平方根界由已发表的有限区间定理推出。两个相邻区间保留同一求和与主项，故都由该界得到。对两条无界区间结论，有限区间内的平方根界经引理 3.1 转化为目标估计，剩余范围由独立估计覆盖。对四个奇素数幂，分母 $3361$ 提供了扣除 $log x$ 的余量。对较宽的模数范围，模 $105$ 单独适用节点证书与解析估计。

将定理 1.1 记为 $F$，两个相邻区间的推论记为 $S_1,S_2$，奇素数幂和奇合数的无界区间结论分别记为 $P$ 和 $C$。则证明中的依赖关系为
$ F arrow.r.double (S_1 and S_2), quad (F and G) arrow.r.double (P and C). $ <e-implications>
右侧蕴含使用文献给出的独立补集估计。由于 $F$ 已由定理 1.9 的有限区间结果确立，零点结论 (G) 及两种补集估计也各有出处，五条数学陈述均成立。

#heading(level: 1, numbering: none)[附录　有理数界与有限区间复算]

#heading(level: 2, numbering: none)[A.1　对数的单向舍入]

对正整数 $n$ 取 $e=floor(log_2 n)$，令 $z=(n-2^e)/(n+2^e)$。于是 $0<=z<=1/3$，且
$ log n = e log 2+2 sum_(j=0)^15 frac(z^(2j+1),2j+1)+R(z), quad
  0<=R(z)<=frac(2 z^33,33(1-z^2)). $ <e-log>
这是由展开 $log((1+z)/(1-z))$ 得到的，余项中各分母 $33,35,dots$ 可统一换成 $33$ 取上界。对 $log 2$ 取 $z=1/3$、去掉式中的 $e log 2$ 项。给定尺度 $S$，可先把每一项乘以 $S$，分别向下和向上取整，再对上界加入向上取整的余项。使用整数比较可精确执行这些操作。

第 5 节的 $lambda_(-) (n),lambda_(+) (n)$ 先取 $S=10^15$ 计算整数包围，再将两端除以 $10^9$ 向外取整。所得整数满足 $lambda_(-) (n)<=10^6 log n<=lambda_(+) (n)$。同一公式可得 $2.302<log 10<2.303$、$32.331<log X_*<32.332$ 以及正文用到的模数对数界。圆周率下界 $3.141592<pi$ 可以由 Machin 公式
$ frac(pi,4)=4 arctan(frac(1,5))-arctan(frac(1,239)) $
及反正切交错级数取前十项得到。两个端点分别取相反方向的余项界，误差小于下一项。

#heading(level: 2, numbering: none)[A.2　跳点检查]

Bennett 等人在附录 A.3 中的计算利用了 $psi$ 的跳点结构。对固定的既约类，若某一段内没有素数幂跳点，设这段的 $psi$ 值为 $P>=0$。则
$ frac(E(t;q,a),sqrt(t))=frac(P,sqrt(t))-frac(sqrt(t),phi(q)), $
其导数为 $-P/(2t^(3/2))-1/(2phi(q)sqrt(t))<0$。这个带符号的归一化误差在段内递减，所以绝对值在端点取到最大值。对整数区间，在每个实际跳点 $m$ 检查 $m-1$ 和 $m$，并补查全区间的两端。这样既包含跳跃发生前的取值，也包含加上 $Lambda(m)$ 后的取值。#cref(1)

在复算中，每个对数权重按 @e-log 用尺度 $S=10^12$ 包围。若 $l$ 和 $h$ 是当前累计权重乘以 $S$ 的整数下界和上界，写
$ D= max(h phi(q)-n S, thin  n S-l phi(q),0). $
为验证统一平方根界在整数 $n$ 处的结论，只需检查
$ (200 D)^2 <= (349 S phi(q))^2 n, $ <e-square>
因为 $1.745=349/200$，且待平方的两侧均非负。权重通过埃拉托斯特尼筛得到素数后，依次生成各素数的正整数次幂。每个跳点按模 $q$ 的余数更新相应累积界。这个计算还可按筛段进行。每段标记合数时只需考虑不大于该段上端平方根的素数，并把标记起点取为 $p^2$ 与段内首个 $p$ 的倍数中的较大者。

#figure(
  numeral-table((1.00fr, 1.00fr, 1.10fr, 1.10fr),
    ([上限], [素数幂数], [既约类的更新次数], [端点比较次数]),
    [8 192], [1 078], [50 381], [104 762],
    [1 000 000], [78 734], [3 700 050], [7 404 100],
  ),
  caption: [对统一平方根界的独立有限区间复算。各行均涉及 47 个模数和 2 000 个既约类],
)

表 5 的端点比较计入每个既约类的首尾检查。所有比较均满足 @e-square。两行各自给出对应前缀的检查结果，完整的 $1<=x<=10^13$ 由定理 1.1 处理。在这个范围内，若改为逐个检查同余候选，访问次数为
$ sum_(q=7,9,dots,99) sum_(0<=a<q, thin  gcd(a,q)=1)
    (1+floor(frac(10^13-a,q))) = 378762865334063. $
这个计数包括权重为零的候选。采用稀疏跳点，访问与估计有关的实际权重，而跨越多个跳点时还可使用下面的端点充分条件。

令 $L(u)<=psi(u;q,a)$ 和 $psi(w;q,a)<=U(w)$。设 $c=1.745$。对闭区间 $[u,w]$，若
$ U(w) <= frac(u,phi(q))+c sqrt(u), quad
  L(u) >= max(frac(u,phi(q))-c sqrt(u),frac(w,phi(q))-c sqrt(w)), $ <e-block>
则区间中每一点都满足平方根界。第一项利用 $t/phi(q)+c sqrt(t)$ 递增。第二项利用 $t/phi(q)-c sqrt(t)$ 的凸性，因此其上界可由两端给出。这个判据允许一个区间跨越多个跳点，也适用于后一个函数尚在下降的小 $t$ 区段。

获得端点界的另一种方式是把每个权重写成素数因子的对数。若 $P(x)$ 为该既约类中各个 $p^k<=x$ 对应的底数 $p$ 的乘积，则 $psi(x;q,a)=log P(x)$。可用 $[l 2^e,h 2^e]$ 包围 $P(x)$。新乘一个 $p$ 后，若要增加公用指数 $e$ 一个整数 $r$，就把下、上端基数分别改为 $floor(l p/2^r)$ 和 $ceil(h p/2^r)$，并保持下端基数为正。对两端取对数再使用 @e-log，即可为 @e-block 提供所需的两侧界。

#heading(level: 2, numbering: none)[A.3　四个素数幂的有限区间插值]

对素数幂模数，在 $10^12$ 与 $T_q$ 之间可由定理 1.1 构造一个网格证书。令 $u_0=10^12$，递推
$ u_(i+1)=min(T_q,u_i+floor(frac(phi(q)u_i,128000))). $ <e-stride>
每次前进至少一个整数，且 $T_q$ 必为最后一个节点。在全部节点上，定理 1.1 给出 $abs(E(u_i;q,a))<=u_i/500000$，因为 $1.745/sqrt(u_i)<=1.745 dot 10^(-6)<1/500000$。

在相邻节点 $u<=w$ 之间，用与 @e-mono-105 相同的单调性论证，得到
$ abs(E(x;q,a))<=frac(w,500000)+frac(w-u,phi(q))
   <= x (frac(1+42/128000,500000)+frac(1,128000))
   < frac(x,101000). $
这里用了 $phi(q)<=42$ 及 @e-stride 给出的宽度界。因 $x<=T_q<=10^13$，有 $log x<30$，且
$ B_(3360) (x)-frac(x,101000)
   >= x (frac(1,100800)-frac(1,101000)) >30. $
所以该插值再次推出定理 1.4 的低段目标。四个模数按 $q=9,25,27,49$ 的顺序，网格节点数分别为 $47872$、$14129$、$15791$、$6712$。其中 $T_q$ 作为最后一个节点包含在网格内，也属于解析段。

#heading(level: 2, numbering: none)[A.4　模 105 节点计算的卷积恒等式]

本小节说明文献 #cref(7) 中八阶计数的来源。记 $W$ 为所有不超过 $31$ 的素数的乘积，$B=10^9$，设 $F_(W) (n)=1_(gcd(n,W)=1)$。用 $*$ 表示狄利克雷卷积，以 $epsilon$ 表示其单位元，定义 $(D f)(n)=f(n) log n$。恒等式 $log n=log d+log(n/d)$ 给出乘积法则
$ D(f*g)=(D f)*g+f*(D g). $
由于 $F_(W) (m n)=F_(W) (m)F_(W) (n)$，有 $F_W^(-1)(n)=mu(n)F_(W) (n)$，指数 $-1$ 表示卷积逆。同理由 $sum_(d divides n)Lambda(d)=log n$ 得 $(D F_W)*F_W^(-1)=F_W Lambda$，右端为逐点乘积。

写 $S_(B) (n)=F_(W) (n)1_(n<=B)$、$T_B=F_W-S_B$，令 $Q_B=F_W^(-1)*T_B$。于是 $S_B=F_W*(epsilon-Q_B)$。对这一等式应用乘积法则，再卷积 $S_B^(-1)$，可得
$ (D S_B)*S_B^(-1)
  =(D F_W)*F_W^(-1)-(D Q_B)*(epsilon-Q_B)^(-1). $ <e-log-deriv>
因为 $Q_B$ 在 $n<=B$ 时为零，$(D Q_B)*Q_B$ 在 $n<(B+1)^2$ 时为零。因此在这一区间，@e-log-deriv 化为
$ F_(W) (n) Lambda(n)= ((D S_B)*S_B^(-1))(n)+(D Q_B)(n). $ <e-rough-decomp>
这个范围包含全部节点。对于 $F_(W) (n)=0$ 且 $Lambda(n)>0$ 的项，只需累加底数不超过 $31$ 的素数幂。长因子项 $(D Q_B)(n)$ 通过带互素筛的计数及其误差界处理。#cref(7)

短因子一侧令 $A=S_B-epsilon$。其第一个非零位置为 $37$，故 $A^(*k)(n)$ 只有在 $n>=37^k$ 时才可能非零。由卷积几何级数展开 $S_B^(-1)$，再用 $D(A^(*k))=k (D A)*A^(*(k-1))$，在 $n<37^9$ 得
$ ((D S_B)*S_B^(-1))(n)
   =sum_(k=1)^8 frac((-1)^(k-1),k) log n A^(*k)(n). $ <e-eightfold>
所有模 $105$ 的节点都在该范围内。由于 $A$ 只取 $0$ 和 $1$，$A^(*k)(n)$ 正好计数乘积为 $n$ 的有序 $k$ 元组，各因子介于 $37$ 和 $B$，并与 $W$ 互素。对给定剩余类，可以直接按元组乘积的余数汇总。

为降低计数所需的分辨率，对每个因子 $b$ 使用整数分箱 $J(b)=floor(2^17 log b)$。若 $n=b_1 dots b_k$，则
$ sum_(j=1)^k J(b_j) <= 2^17 log n < sum_(j=1)^k J(b_j)+k. $
这给出每个分箱内乘积的对数上下界，并可据此判断一组乘积是否全在节点左侧。对横跨节点的分箱，只将已确定在左侧的部分用于下界，上界则允许计入全部可能在左侧的项。应用 @e-eightfold 时，正系数按同方向合并这些上下界，负系数则互换端点。再将 @e-rough-decomp 中的长因子项与小素数幂项加入，即得到第 6.2 节所用节点证书的数学结构。节点上的定量比较采用文献 #cref(7) 的数据。

#block(breakable: false)[
#heading(level: 1, numbering: none)[参考文献]

#bib(1, "https://doi.org/10.1215/ijm/1552442669")[Bennett, M. A., Martin, G., O’Bryant, K., and Rechnitzer, A. Explicit bounds for primes in arithmetic progressions. _Illinois Journal of Mathematics_ *62* (2018), nos. 1–4, 427–532. #reference-link-text[doi:10.1215/ijm/1552442669].]
#bib(2, "https://ramare-olivier.github.io/Maths/rumely.pdf")[Ramaré, O., and Rumely, R. Primes in arithmetic progressions. _Mathematics of Computation_ *65* (1996), no. 213, 397–425. #reference-link-text[doi:10.1090/S0025-5718-96-00669-2].]
#bib(3, "https://alpo.ge/remark.pdf")[Alpöge, L. 关于黎曼假设及狄利克雷 $L$ 函数推广的研究公告. 2026 年 11 月 20 日. #reference-link-text[公告原文].]
#bib(4, "https://math.mit.edu/~drew/grh/")[Sutherland, A. V. 黎曼 $zeta$ 函数与狄利克雷 $L$ 函数零点结论的独立复核. 麻省理工学院，2026 年 11 月. #reference-link-text[复核记录].]
#bib(5, "https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d65d0c2d393edbde2c334fba20ef69f867488627/lean/Conjectures/Cuts/Task6a9f17c7684bbd0ea37dee19.lean")[哥德巴赫研究台. 小奇合数模数的平滑估计、加权零点和及补集证明. 公开数学资料，2026. #reference-link-text[公开证明].]
#bib(6, "https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/07e1e44ac74545290b22d0ef62b9a08c252b2620/lean/Conjectures/Goldbach/GmUnsmoothPsiAp.lean#L7767")[哥德巴赫研究台. 算术级数中切比雪夫函数的一般显式误差界. 公开研究资料，版本 07e1e44，2026. #reference-link-text[显式估计].]
#bib(7, "https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/47fe62937c0f4a3443af971fc35521c8c49a2b90/lean/Conjectures/Cuts/Taskce118ba595c8acdefcfb4802.lean")[哥德巴赫研究台. 模 $105$ 的误差界、节点证书与解析延拓. 公开数学资料，2026. #reference-link-text[公开证明与计算数据].]
]

#block(above: 1.45em, breakable: false)[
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
