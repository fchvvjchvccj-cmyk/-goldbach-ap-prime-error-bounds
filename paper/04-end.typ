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
$ D= max(h phi(q)-n S,\, n S-l phi(q),0). $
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
$ sum_(q=7,9,dots,99) sum_(0<=a<q,\, gcd(a,q)=1)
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
