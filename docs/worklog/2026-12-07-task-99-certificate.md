# 第 99 题的可核验计算

研究台冻结任务 `L-goldbach-cut-e136ca2f49e6ecaaeabefe9c` 要求对 47 个奇模数、2,000 个既约剩余类和全部整数 $1 ≤ n ≤ 10^{13}$ 证明算术级数上的冯·芒戈尔特和误差至多为 $1.745\sqrt n$。官方 `prepare` 返回的推荐导入列表为空。Bennett 等人在附录 A.3 用区间算术计算了素数幂跳点的误差。[冻结题面](../candidates-2026-12-06.md#task-99) · [论文附录 A.3](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf#page=87)

## 乘积区间

[Lean 源码](../../lean/Task99Certificate.lean) 用正整数乘积表示加权和。每个素数幂贡献其素数底数，取乘积的自然对数便得到冻结式中的和。`ProductBox` 用上下两个整数和一个公共二进制指数包住精确乘积。乘积变大时，上下界分别向外取整。所有舍入、对数常数、绝对值两侧和右端点都在 Lean 中证明。

第一版 `checkBlocks` 遍历每个既约剩余类中的候选整数，在与下一候选点之间的常值段检查两个端点。若直接执行到冻结上限，需要访问 378,762,865,334,063 个候选整数。这个计数为所有既约对的 `1 + (10^13 - a) / q` 的整数和。

## 跨越多个素数幂的区间

[区间检查器](../../lean/Task99Grid.lean) 利用正整数乘积随上限单调的性质。在闭区间 $[l,r]$ 上，用右端乘积的对数上界检查左端的正偏差，用左端乘积的对数下界检查右端的负偏差。`ProductBox.bound_between` 证明两项整数平方不等式成立时，区间中每个整数均满足冻结误差界。证明也覆盖 $x/\phi(q)-1.745\sqrt{x}$ 在小 $x$ 处先下降的情形。

从候选点 $u$ 开始，每次前进 $q$ 的整数倍。步数为 $\max(1,\lfloor\min(\lfloor u/8\rfloor,\lfloor\phi(q)\lfloor\sqrt u\rfloor/2\rfloor)/q\rfloor)$。相邻窗口首尾相接，末窗裁到指定上限。在 $H=10^6$ 时，按 2,000 个既约对累加，原算法有 37,876,297 个候选点窗口，新算法有 257,198 个窗口。两者都另有每个剩余类首个候选点前的一次检查。

对 $H=10^{13}$，新算法的候选点窗口数至多 842,662,270。这个数可以只按模数和分段计算。在 $[A,B)=[4^k,\min(4^{k+1},H+1))$ 内，相邻窗口起点至少相距 $q\cdot\mathrm{gridStride}(q,\phi(q),A)$。将区间长度除以这个间距向上取整，再乘 $\phi(q)$，对各段和 47 个模数求和便得到上述上界。这是窗口数量的上界，实际端点乘积仍需计算。

## 分段筛与跳点

[筛表](../../lean/Task99Sieve.lean) 从每个小素数的平方开始标记其倍数。一个合数只要取得任一素因子，就能判断它是否为该素因子的幂。未标记且大于一的数由最小素因子平方界证明为素数。`weightFromBlock_eq` 对任意段首和段长证明查表值等于原权重，包括段首恰为素数平方的情况。

[稀疏检查器](../../lean/Task99Sparse.lean) 默认每段筛 65,536 个整数。各段共用同一个跳点列表的定义，`segmentedPrimeJumps_eq` 证明拼接结果恰好包含全部素数幂。对每个模数，按余数将跳点分组，各组按顺序累计。到 $10^6$ 共有 78,734 个素数幂，在全部既约剩余类中共更新乘积 3,700,050 次。每段的稠密筛表可以释放，全部跳点仍保存在内存中。

## 验证

使用 Lean 4.36.0 和研究台锁定的 Mathlib，开启 `-DwarningAsError=true` 编译。`verifiedPrefix` 证明了所有允许参数在 `1 ≤ n ≤ 1024` 的结论。[新的闭合定理](../../lean/Task99GridPrefix.lean) `verifiedGridPrefix` 把全部 2,000 个既约剩余类的正式结论扩到 `1 ≤ n ≤ 8192`。它按模数和余数分组，以 `decide +kernel` 验证每组，使用直接权重计算。以 $q=99,a=98,n=8192$ 实例化成功。`#print axioms` 对新闭合定理、筛表和稀疏检查器的正确性定理均只列出 `propext`、`Classical.choice` 和 `Quot.sound`。

在同一次单线程 Lean 调用中，以内核验证 $q=7$、全部既约剩余类、$1≤n≤2048$。原算法耗时 6.99 秒，区间算法耗时 2.65 秒。核验分段筛时还检查了区间 $[120,128]$ 中的 $121=11^2$、$125=5^3$、$127$ 和 $128=2^7$，并以 16 个整数为一段验证了 $q=7$ 到 $128$ 的稀疏计算。

在同一单线程 Lean 进程对 $10^6$ 复测，逐候选点查筛表的区间算法用时 35.08 秒，分段筛加稀疏跳点算法用时 13.41 秒，两者对全部模数和既约剩余类都返回 `true`。可用 `#eval checkSievedPrefix 1000000` 重现后者。这是运行程序得到的复核结果。将这个数值范围写成可供其他题引用的正式定理还需要内核证书。

研究台现有受信拆题以第 99 题为输入。公开的同题数值讨论报告了普通程序在 `n ≤ 10^12` 的计算。本地闭合定理仍缺 `8193 ≤ n ≤ 10^13` 的正式覆盖。[受信拆题的参数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fd88712b4/lean/Conjectures/Cuts/Cutfd3af527de09cf148c3333e6.lean#L9) · [同题讨论](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8327)

## 完整提交的限时运行

完整候选源码的提交为 `8f637b489`。研究台保密回执 `9e77ed90f351e20c2d7a0e06c328e21cac57eaa0` 的裁决为 `REJECTED`，回执给出的诊断为 Lean 源码编译错误。

2026-12-07，在本地对同一提交的原文件运行 Lean 4.36.0，使用锁定的 Mathlib、单线程、3072 MiB 内存上限和 120 秒时限。Lean 在 12.659 秒时自行退出，退出码为 1。`fullRangeCheck` 的 `decide +kernel` 在第 639 行第 2 列触发内核递归深度限制。本次本地编译输出如下。

```text
Conjectures/Cuts/Taske136ca2f49e6ecaaeabefe9c.lean:639:2: error: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
```

## 二分修订与第二次提交

[修订后的检查器](../../lean/Task99Balanced.lean) 对每个既约剩余类按候选点个数二分。因为 $7\cdot 2^{41}>10^{13}$，41 层就能覆盖冻结范围。各段独立包住精确乘积，合并时对整数尾数向外取整。试除较大整数时也二分查找因子。`balancedFactor_eq` 和 `checkBalancedAll_sound` 分别证明了权重与原定义相等，以及检查成功足以推出冻结式。全范围证书使用局部递归深度限额 4096。

第一版二分程序的完整测试在 20.846 秒后报告 `decide` 无法完成归约，诊断指向 $q=7,u=15$ 的窗口比较。最终版本用整数平方比较选择窗口，并用内核逐项验证的表读取 $q≤100$ 的欧拉函数值。该窗口比较按定义归约成功，$q=7,a=1$ 到 4096 的检查通过了内核，全部允许参数到 8192 的程序复核返回 `true`。

第二次提交的单文件为 `7a9fbb46a`，保密回执为 `be04aded608956de089bc854411068c18c9b64c6`。提交前对同一文件做限时 120 秒测试，使用 Lean 4.36.0、单线程、3072 MiB 内存限额。进程在 21.392 秒后以退出码 1 结束，第 531 行 `fullRangeCheck` 的诊断是 `(kernel) excessive memory consumption detected`。源码 SHA-256 为 `e2546dd1995beb7b81cc055f08d4d0a857e4e2fb29205437fb1abd4d281d1bba`。
