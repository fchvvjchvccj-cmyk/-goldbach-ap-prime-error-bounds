from pathlib import Path

root=Path("D:/codex/2026-12-07/goldbach-paper-01a24c")
path=root/"03-cases.typ"
s=path.read_text(encoding="utf-8")
s=s.replace("比较在 $x=X_*$ 生效，此后保持成立。结合上一节可得以下结论。","比较在 $x=X_*$ 生效，此后保持成立。结合第 5.1 节可得以下结论。")
s=s.replace("因此 定理","因此定理").replace("由于 定理","由于定理")
s=s.replace("这里引用完整节点证书，以下证明它为何足以控制节点之间的每个整数。","附录 A.4 给出该计数的截断恒等式。这里引用完整节点证书，并证明它如何控制节点之间的每个整数。")
at="这些比较连同命题 5.1 表明"
position=s.index(at)
s=s[:position]+"""以表 4 的模 $49$ 首段为例。由 @e-prime-cond，$A_49=(11/6) log 7$ 且 $P_49=0$。当 $u=9.04 dot 10^12$、$w=9.08 dot 10^12$ 时，$v=42$、$s_-=3006659$、$s_+=3013304$。按附录 A.1 的单向舍入，依次得到
$ lambda_(+) (u)=29832681, quad lambda_(+) (w)=29837096, $
$ H=10487732, quad A^+=3567503, quad Z^+=25984347. $
代入 @e-upper-int 和 @e-lower-int，得到 $U_(u,w,49)=29985502$、$V_(u,3361)=29986334$。所得余量 $832$ 对 $[u,w]$ 上每个实数都有效，其单位为归一化误差的百万分之一。上述计算由同一组端点上界和下界完成，在这里采取更密的分段以保留正余量。

"""+s[position:]
path.write_text(s,encoding="utf-8")

path=root/"04-end.typ"
s=path.read_text(encoding="utf-8")
i=s.index("#heading(level: 1, numbering: none)[参考文献]")
s=s[:i]+"""#heading(level: 2, numbering: none)[A.4　模 105 节点计算的卷积恒等式]

本小节说明文献 #cref(7) 中八阶计数的来源。记 $W$ 为所有不超过 $31$ 的素数的乘积，$B=10^9$，设 $F_W(n)=1_(gcd(n,W)=1)$。用 $*$ 表示狄利克雷卷积，以 $epsilon$ 表示其单位元，定义 $(D f)(n)=f(n) log n$。恒等式 $log n=log d+log(n/d)$ 给出乘积法则
$ D(f*g)=(D f)*g+f*(D g). $
由于 $F_W(mn)=F_W(m)F_W(n)$，有 $F_W^(-1)(n)=mu(n)F_W(n)$，指数 $-1$ 表示卷积逆。同理由 $sum_(d divides n)Lambda(d)=log n$ 得 $(D F_W)*F_W^(-1)=F_W Lambda$，右端为逐点乘积。

写 $S_B(n)=F_W(n)1_(n<=B)$、$T_B=F_W-S_B$，令 $Q_B=F_W^(-1)*T_B$。于是 $S_B=F_W*(epsilon-Q_B)$。对这一等式应用乘积法则，再卷积 $S_B^(-1)$，可得
$ (D S_B)*S_B^(-1)
  =(D F_W)*F_W^(-1)-(D Q_B)*(epsilon-Q_B)^(-1). $ <e-log-deriv>
因为 $Q_B$ 在 $n<=B$ 时为零，$(D Q_B)*Q_B$ 在 $n<(B+1)^2$ 时为零。因此在这一区间，@e-log-deriv 化为
$ F_W(n) Lambda(n)= ((D S_B)*S_B^(-1))(n)+(D Q_B)(n). $ <e-rough-decomp>
这个范围包含全部节点。对于 $F_W(n)=0$ 且 $Lambda(n)>0$ 的项，只需累加底数不超过 $31$ 的素数幂。长因子项 $(D Q_B)(n)$ 通过带互素筛的计数及其误差界处理。#cref(7)

短因子一侧令 $A=S_B-epsilon$。其第一个非零位置为 $37$，故 $A^(*k)(n)$ 只有在 $n>=37^k$ 时才可能非零。由卷积几何级数展开 $S_B^(-1)$，再用 $D(A^(*k))=k (D A)*A^(*(k-1))$，在 $n<37^9$ 得
$ ((D S_B)*S_B^(-1))(n)
   =sum_(k=1)^8 frac((-1)^(k-1),k) log n A^(*k)(n). $ <e-eightfold>
所有模 $105$ 的节点都在该范围内。由于 $A$ 只取 $0$ 和 $1$，$A^(*k)(n)$ 正好计数乘积为 $n$ 的有序 $k$ 元组，各因子介于 $37$ 和 $B$，并与 $W$ 互素。对给定剩余类，可以直接按元组乘积的余数汇总。

为降低计数所需的分辨率，对每个因子 $b$ 使用整数分箱 $J(b)=floor(2^17 log b)$。若 $n=b_1 dots b_k$，则
$ sum_(j=1)^k J(b_j) <= 2^17 log n < sum_(j=1)^k J(b_j)+k. $
这给出每个分箱内乘积的对数上下界，并可据此判断一组乘积是否全在节点左侧。对横跨节点的分箱，只将已确定在左侧的部分用于下界，上界则允许计入全部可能在左侧的项。应用 @e-eightfold 时，正系数按同方向合并这些上下界，负系数则互换端点。再将 @e-rough-decomp 中的长因子项与小素数幂项加入，即得到第 6.2 节所用节点证书的数学结构。节点上的定量比较采用文献 #cref(7) 的数据。

"""+s[i:]
path.write_text(s,encoding="utf-8")

