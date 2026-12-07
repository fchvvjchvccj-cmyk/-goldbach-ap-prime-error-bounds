# Goldbach · 等差数列中素数分布的显式误差界

本仓库汇集与哥德巴赫猜想相关的五项 Lean 4 研究，聚焦奇模数下等差数列中的素数分布。工作包括对有限区间的正式验证、对大数范围的误差估计，以及不同误差界之间的证明归约。

## 论文

[《小奇模数下素数幂分布的显式误差界》PDF](output/pdf/explicit-prime-power-bounds.pdf)

论文由 fchvvjchvccj-cmyk 署名，给出五条误差界的数学推导，说明所用解析前提和适用区间。正文引文可跳到文末对应条目，文末条目可打开来源。

## 研究对象

给定奇模数 $q$ 和与 $q$ 互素的剩余类 $a$，切比雪夫函数 $\psi(x;q,a)$ 对等差数列中不超过 $x$ 的素数幂加权求和。每个素数幂 $p^k$ 的权重是 $\log p$。研究考察它与主项 $x/\varphi(q)$ 的偏差，其中 $\varphi$ 是欧拉函数。

$$
E(x;q,a)=\psi(x;q,a)-\frac{x}{\varphi(q)}.
$$

## 五项成果

各项估计都保留 $\gcd(a,q)=1$ 的条件，并取整数 $x$。表中的条件归约已用 Lean 4.36.0 检查，表示在相应前提下可以得到目标误差界。

| 研究内容 | 模数与目标区间 | 目标误差界 | 验证进展 |
| --- | --- | --- | --- |
| 小奇模数的有限区间估计 | 奇数 $`5<q\le100`$<br> $`1\le x\le10^{13}`$ | $\lvert E\rvert\le1.745\sqrt{x}$ | Lean 内核已验证全部 2,000 个既约剩余类在 $1\le x\le8192$ 上的结论。<br>[已核验区间](lean/Task99GridPrefix.lean) · [候选 Lean 文件](lean/Conjectures/Cuts/Taske136ca2f49e6ecaaeabefe9c.lean) |
| 奇合数模数的平方根型误差界 | 奇合数 $`3\le q\le52`$<br> $`10^{10}\le x\le10^{11}`$ | $\lvert E\rvert\le4\sqrt{x}$ | 条件归约已核验。<br>[候选 Lean 文件](lean/Conjectures/Cuts/Taska524b481c147274b52d61807.lean) |
| 相邻区间的平方根型误差界 | 奇合数 $`3\le q\le52`$<br> $`10^{11}<x\le10^{12}`$ | $\lvert E\rvert\le4\sqrt{x}$ | 条件归约已核验。<br>[候选 Lean 文件](lean/Conjectures/Cuts/Task2ad0eab4fc1ead57a1ac07f4.lean) |
| 奇素数幂模数的对数型误差界 | $`q\in\{9,25,27,49\}`$<br> $`x\ge10^{12}`$ | $\lvert E\rvert\le\frac{x}{3360\log x}-\log x$ | 高区间证明通过独立 Lean 内核检查，低区间的条件归约已核验。<br>[候选 Lean 文件](lean/Conjectures/Cuts/Task0ad539d62a93ecfbfe274a9d.lean) |
| 奇合数模数的对数型误差界 | 奇合数 $`3\le q\le105`$<br> $`x\ge10^{12}`$ | $\lvert E\rvert\le\frac{x}{3360\log x}$ | 条件归约已核验。<br>[候选 Lean 文件](lean/Conjectures/Cuts/Task6e0f1bf5168b5b9e6f14218d.lean) |

## 验证进展

有限区间的基础估计取自 Bennett、Martin、O’Bryant 和 Rechnitzer 的定理 1.9。[论文原文](https://arxiv.org/pdf/1802.00085#page=8)

同一估计已做数值复核至 $10^6$。完整的 Lean 定理仍需把内核验证从 $8192$ 扩展至 $10^{13}$，再核验以这条估计为前提的完整证明。

### v0.1.0 分块计数与断点核验

计数器按段复用筛表。Lean 内核可以分别核验 47 个奇模数，并把每段的累计值与前段证明衔接。以 $10^{13}$ 为目标的五分钟续算从端点 4 核验到 9，峰值内存提交量为 3.96 GiB。这次测试验证了断点恢复，已有正式上限仍为 8,192。[使用方法与回归记录](docs/worklog/task99-count-v0.1.0.md)

## 项目文件

- [Lean 源码](lean/)包括五项候选证明、条件归约和有限区间核验程序。候选证明使用 Lean 4.36.0，部分模块还依赖上游的解析引理与计算数据。按表中范围解读各项核验结果。[上游仓库](https://github.com/CGandGameEngineLearner/goldbach-proofs)
- [命题快照](docs/candidates-2026-12-06.md)和[研究记录](docs/worklog/)保留各项任务的范围、计算方法与验证记录。[原工作区说明](docs/workspace/README.md)
- [数值复算程序](paper/check_bounds.py)用于复核论文中的误差界。
- [项目工具](tools/goldbach.py)和[上游许可](licenses/upstream-Apache-2.0.txt)随项目留档。

## 许可证

本仓库的原创内容采用 [MIT 许可证](LICENSE)。随仓库分发的第三方内容适用各自的许可，其中 `tools/goldbach.py` 适用 [Apache-2.0](licenses/upstream-Apache-2.0.txt)。
