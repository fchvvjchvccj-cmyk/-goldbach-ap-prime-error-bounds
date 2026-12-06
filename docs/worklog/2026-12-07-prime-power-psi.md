# 四个奇素数幂模数的显式 ψ 估计

2026-12-06 至 12-07 的本地研究记录。题号为 `L-goldbach-cut-0ad539d62a93ecfbfe274a9d`，选题时为 3567 分。证明保存在本地分支 `codex/goldbach-0ad539d6` 的提交 `7398baa439f665f91667d2de654ad1ae0cbb89d3`，唯一文件为 `lean/Conjectures/Cuts/Task0ad539d62a93ecfbfe274a9d.lean`。本记录单独保存在本地文档分支。

## 结论与覆盖范围

记 $E=\psi(x;q,a)-x/\varphi(q)$，$L=\log x$。冻结命题要求 $|E|\le x/(3360L)-L$。$3\le q\le51$ 的奇合数素数幂恰为 $9,25,27,49$，分别有 $6,20,18,42$ 个既约剩余类。指数至少为 2，底数只可能为 $3,5,7$，逐一取不超过 51 的幂即可。

| 整数区间 | 适用范围与依据 | Lean 文件中的入口 |
|---|---|---|
| $10^{12}\le x<10^{13}$ | 四个模数，全部既约剩余类。BMOR 定理 1.9 给出 $1.745\sqrt{x}$ | `of_task99` 在这一段传入 `a.Coprime q` 并使用 `h99` |
| $10^{13}\le x\le110\cdot10^{12}$ | 所有 $3\le q\le99$ 的奇合数，八段整数证书 | `slabBound`，由 `highRange` 调用 |
| $110\cdot10^{12}\le x$ | 同一组模数，显式解析估计和单调性 | `tailBound`，由 `highRange` 调用 |

第 99 题为 `L-goldbach-cut-e136ca2f49e6ecaaeabefe9c`。论文定理 1.9 对这里每个 $q$ 给出 $x_2(q)=10^{13}$。对整数 $N$ 取原文的 $x=N$、$y=N$，两个端点均包含。论文式 (1.5) 对每个 $p^k\le N$ 加 $\log p$。冻结式用 `Finset.range (N+1)` 包含右端点，零项的 von Mangoldt 权重为零。对 $a$ 的全部应用都保留互素条件。[BMOR 定理 1.9](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf#page=8) · [论文式 (1.5)](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf#page=3)

## 模 49 的左端点

下表取 $x=10^{12}$、$\varphi(49)=42$。末列是上界减去目标右端，单位与 $\psi$ 相同。表中小数给出路线比较。对整段的推导见下节。

| 候选估计 | 左端点数值 | 与目标的差 |
|---|---:|---:|
| 目标 $x/(3360L)-L$ | 10,771,164.876500 | 0 |
| `GmUnsmoothPsiAp` | 70,161,536.345442 | +59,390,371.468942 |
| 上游四极点平滑公式外推，仅作诊断 | 25,782,611.707166 | +15,011,446.830666 |
| Ramaré–Rumely 表 1，$x_0=10^{10}$，$0.017015x/42$ | 405,119,047.619048 | +394,347,882.742548 |
| BMOR 定理 1.9，$1.745\sqrt{x}$ | 1,745,000 | −9,026,164.876500 |

`GmUnsmoothPsiAp` 的右端是 $\sqrt{x}(L^2/(8\pi)+\log(q)L/(2\pi)+3L/4+\log(q)/2)$。四极点公式取 $\delta=168/\sqrt{x}$，平均对数导子为 $(11/6)\log7$，素因子极点修正为零。其已证明的使用条件是 $x\ge10^{13}$。Ramaré–Rumely 的常数按 $x/\varphi(q)$ 归一化。[显式估计源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/07e1e44ac74545290b22d0ef62b9a08c252b2620/lean/Conjectures/Goldbach/GmUnsmoothPsiAp.lean#L7767) · [四极点估计](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d65d0c2d393edbde2c334fba20ef69f867488627/lean/Conjectures/Cuts/Task6a9f17c7684bbd0ea37dee19.lean#L4593) · [Ramaré–Rumely 表 1](https://ramare-olivier.github.io/Maths/rumely.pdf#page=23)

## 全区间中的对数余量

当 $x\ge10^{12}$ 时，$L/\sqrt{x}$ 递减，且在左端点小于 $30/10^6$，故 $10000L\le\sqrt{x}$。由 $1.745\cdot3361=5864.945<10000$ 及 $3360\cdot3361=11292960<10000^2$，得到

$$
1.745\sqrt{x}\ \le\ \frac{x}{3361L}
\ \le\ \frac{x}{3360L}-L .
$$

第二步等价于 $3360\cdot3361\,L^2\le x$。这给出了从论文定理到低区间目标的完整推导，也给出了高区间收紧分母后所需的余量。

上游分段估计把误差除以 $\sqrt{x}$，各项以 $10^{-6}$ 为单位向外取整。新源码把预算分母改为 3361，重新执行同一整数判定。八段相邻端点为 $(10,10.4,11,12,14,18,26,45,110)\cdot10^{12}$。每行比较对应区间内的统一上界和统一预算下界。用独立的 Python 整数实现复算全部 $8\times25=200$ 项，四个指定模数各自最小的“预算减上界”如下。[上游判定和分段列表](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d65d0c2d393edbde2c334fba20ef69f867488627/lean/Conjectures/Cuts/Task6a9f17c7684bbd0ea37dee19.lean#L4884)

| $q$ | 最小整数余量 | 所在区间 |
|---:|---:|---|
| 9 | 660748 | 第一段 |
| 25 | 1110611 | 第一段 |
| 27 | 947618 | 第一段 |
| 49 | 1175067 | 第一段 |

当 $x\ge110\cdot10^{12}$ 时，取 $x_0=110\cdot10^{12}$，有 $32.331\le\log x_0\le32.332$、$\sqrt{x_0}\ge10488088$ 和 $\log q\le4.596$。函数 $(\log x)^k/\sqrt{x}$ 对 $k=1,2,3$ 在该半轴递减。将上述有理数界代入四项显式估计，乘以 $3361L/x$ 后的上界为 $15668063126150527/16474164226000000<0.952$。因此尾段同样满足分母 3361 的估计，可用前式扣除 $L$。`Main` 中的 `LFunction_ne_zero_of_half_lt_re` 提供显式估计所需的非零性证明。[上游无界区间推导](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d65d0c2d393edbde2c334fba20ef69f867488627/lean/Conjectures/Cuts/Task6a9f17c7684bbd0ea37dee19.lean#L5379)

## 依赖与核验状态

| 已核验模块 | 社区模块总数，含自身 | 声明与使用条件 |
|---|---:|---|
| `Conjectures.Cuts.Task580dd51523aef959cff5e8b9` | 17 | `ModNineComplete.sum9`、`ModTwentyFiveAnalyticTail.sum25`、`ModTwentySevenAnalyticTail.sum27` 统计非主特征。最终定理的分母为 840，模数至多 30。当前证明不依赖此模块 |
| `Conjectures.Cuts.Task6a9f17c7684bbd0ea37dee19` | 11 | 公开结论对本题模数要求 $x>10^{13}$，分母为 3360。新证明用 `open private … from …` 引用已检查的内部声明，重新检验分母 3361 的数值条件，包含左端点 |
| `Conjectures.Goldbach.GmUnsmoothPsiAp` | 9 | 前提为 $x\ge100$、$q\ge3$、$\gcd(a,q)=1$ 及上述非零性条件。本文件经上一模块传递引用 |

在官方 `main` 提交 `47fe62937c0f4a3443af971fc35521c8c49a2b90` 上，三个原始模块的源码摘要与受信清单一致。条件文件的 11 个直接和间接社区模块也逐个匹配。复核时清单有 7204 项，第 99 题的目标模块尚未列入。同题讨论另外给出了四模数计算的实测成本。[受信清单](https://www.goldbach.tech/verified-imports.json) · [特征和源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3ef351d5f/lean/Conjectures/Cuts/Task580dd51523aef959cff5e8b9.lean) · [同题讨论](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8354)

提交中的源文件共 33778 字节，已通过官方 CLI 的本地静态守卫。`of_task99` 以第 99 题为参数，其结论与 `prepare` 的冻结命题逐字节一致。核对了 14 个内部声明、三个复用代码段和上表整数余量。本机缺少锁定的 Lean 及依赖缓存，整个文件尚未经 Lean 编译。`status --gap … --wait` 对本地提交返回 `No direct submission receipt for this task at the current commit.`

第 99 题在纸笔证明中直接引用 BMOR 定理即可。研究台所需的剩余证明项必须对 $q\in\{9,25,27,49\}$、$0\le a<q$、$\gcd(a,q)=1$、$10^{12}\le x<10^{13}$ 成立。提供该区间的直接 Lean 证明即可补全冻结定理。若复用 `of_task99`，其参数要求第 99 题原有的完整范围。可在其模块正式获验后，将真实声明应用给 `of_task99`，用冻结定理名导出结论。

报备最初取得 2600，连续 HTTP 502 后研究台返回 `display_lease_inactive`。同题重新报备取得 2637。研究进程每 60 秒发起续约，日志记录 16 次成功、6 次失败。研究结束时进程及其续约线程已退出。本次无权威裁决或 `published_sha`，证明和记录均仅保存在本机。


## 12 月 7 日的独立编译与区间细化

此阶段的证明提交为 `0e88d489116b26630538e5a5fb562b780f0a4975`。分支相对官方基线仍只增加冻结题指定的 Lean 文件。在各模数的解析起点和十万亿之间，每个模数使用三个闭区间。表中三个端点的单位为 $10^{10}$。最后一段的右端点同为 $1000\cdot10^{10}$。

| 模数 | 解析起点 | 第二段起点 | 第三段起点 | 段间最小整数余量 | 低区间网格节点数 |
|---:|---:|---:|---:|---:|---:|
| 9 | 943 | 946 | 968 | 1,013 | 47,872 |
| 25 | 909 | 914 | 950 | 164 | 14,129 |
| 27 | 921 | 924 | 945 | 662 | 15,791 |
| 49 | 904 | 908 | 936 | 678 | 6,712 |

上表的整数余量等于每段目标的保守整数下界减去误差的整数上界，其单位是 $\sqrt{x}/10^6$。两条上游平滑引理的平方根下界从 3,162,277 调整为 3,000,000，推导它们在 $x\ge9\cdot10^{12}$ 的版本。离散检查取整个区间两端的单向取整界。

独立运行锁定的 Lean 4.36.0 并恢复了官方 Mathlib 的全部 9117 个缓存文件。使用原定义作独立内核检查，`tightSlabs` 和 `nearChecks` 通过，共检查 212 对模数和区间。第二个检查文件从实际源码抽出对数和导数证明，验证了模数分类和

\[
10.7\sqrt{x}\le x/(3360\log x)-\log x \qquad(x\ge10^{12}).
\]

第三个检查文件证明了下列网格覆盖、插值不等式以及它们与冻结命题的衔接。衔接检查显式传入高区间定理。三项独立检查均只使用 Lean 的 `propext`、`Classical.choice`、`Quot.sound`。

在有限计算备选路线中，设 $T_q$ 为表中解析起点。节点从 $u_0=10^{12}$ 开始，按 $u_{i+1}=\min(T_q,u_i+\lfloor\varphi(q)u_i/128000\rfloor)$ 前进，包含 $T_q$。若每个节点和既约剩余类的绝对误差至多为 $u_i/500000$，利用 von Mangoldt 函数非负以及相邻节点间的宽度，便得段内任意整数的误差至多为 $x/101000$。Lean 同时验证该上界落在冻结预算内。四个模数合计 84,504 个节点，逐既约剩余类计有 1,135,954 个值。节点误差仍需证明。

对已核验模 105 代码的七阶和八阶粗数乘积做了额外的离线整数测算。在最大的截点 $9.43\cdot10^{12}$ 以下，七阶有 1,569,525 个非降元组、2,774,044,814 个有序元组，八阶分别有 198 个和 77,928 个。截在模 49 的 $9.04\cdot10^{12}$ 时，七阶分别有 1,449,526 个和 2,537,147,369 个。该测算用因子排序和多项式系数计数，用逐因子的有理对数上下界估计各剩余类的矩。其独立八阶 Lean 枚举在 2400 MiB 资源限制下通过了 $10^{12}$ 的零计数，较大截点的独立枚举触发内存限制。加权元组恒等式见[已核验模 105 源文件](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/47fe62937c0f4a3443af971fc35521c8c49a2b90/lean/Conjectures/Cuts/Taskce118ba595c8acdefcfb4802.lean)。

来自官方依赖发布的完整 GRH 包包含所需的 `Main`。已实际加载并检查 `LFunction_ne_zero_of_half_lt_re`。01:00 前重新获取的受信清单有 7242 项，第 99 题尚未列入。其证明由另一位研究者在编写，本地衔接保留题面全部假设，包括 `a.Coprime q`。本阶段租约为 2655，完整证明尚未提交。


## 高区间的内核检查与第 99 题收录跟踪

北京时间 12 月 7 日 01:20，使用锁定的 Lean 4.36.0 完成高区间的独立编译。先从核对过哈希的源码编译 `GmUnsmoothPsiAp` 及其八个社区依赖，再从已验收的 `Task6a9f17c7684bbd0ea37dee19` 抽取本题所用的已证明引理。抽取文件使用独立模块名，省略未用到的模 105 计算。高区间证明本身只调整了这个模块引用。`#print axioms` 显示 `highRange`、`primePowerHighRange` 和 `of_task99` 只使用 `propext`、`Classical.choice`、`Quot.sound`。另用第 99 题和第 3 题各自的完整冻结类型编译了两者之间的蕴含。

对于全部既约剩余类，四个模数已分别从 $9.43, 9.09, 9.21, 9.04$ 万亿起覆盖到无穷，包括各自起点。余下区间均从一万亿开始、在对应起点前结束。01:22:59 重新获取官方受信索引，共 7279 项，第 99 题尚未收录。本地候选提交仍为 `0e88d489116b26630538e5a5fb562b780f0a4975`。本轮结束时已停止模 105 的附属编译，并确认租约 2655 的续约进程退出。当前聊天已启用每五分钟检查，待受信模块收录并核对后接入、私密提交并等候裁决。[研究台受信索引](https://www.goldbach.tech/verified-imports.json)
