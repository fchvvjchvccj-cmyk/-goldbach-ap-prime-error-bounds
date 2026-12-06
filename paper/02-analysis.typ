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

采用文献 #cref(5) 的平滑截断公式及加权零点和估计。记 $T=x^2$，对每个 $chi$，以 $sum_(rho : abs(op("Im") rho)<=T)$ 表示其原始诱导特征的非平凡零点中 $abs(Im rho)<=T$ 的求和，计重数。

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

