# v0.1.0 分块计数与断点核验

此前用 Lean 内核读取长为 65,536 的筛表时，查询整数 4 的素因子标记就会触发递归过深。现在通过筛标记引理查询单点，用等价的逐点权重读取首个跳点。普通计数仍使用分页索引，让 47 个奇模数共用当前段的筛表。

## 三种运行方式

| 参数 | 用途 | 成功时得到的结果 |
| --- | --- | --- |
| `--mode runtime` | 快速数值复算，默认段长 65,536 | 普通程序检查到的端点 |
| `--mode kernel` | 为 47 个模数各生成一条 Lean 声明 | 原布尔检查器 `checkPrefix` 返回真的证明 |
| `--mode checkpoints` | 逐段核验累计值，默认段长 1，可中断和续算 | 已完成端点以内对所有合格模数、剩余类成立的 `covered` 定理 |

## 在 Windows 复现

需要 Lean 4.36.0、带 `psutil` 的 Python，以及与上游锁定版本匹配的已编译 Mathlib。下列命令从本仓库根目录执行。先将 `$packages` 设置为本机上游 Lean 环境的 `.lake/packages` 绝对路径，确保 Lean 4.36.0 的 `lean.exe` 在 PATH 中。

```powershell
$exe = (Get-Command lean.exe).Source
& $exe --version
$env:TEMP = (New-Item -Force -ItemType Directory '.local/tmp').FullName
$env:TMP = $env:TMPDIR = $env:TEMP
$out = (New-Item -Force -ItemType Directory '.local/build').FullName
$libs = Get-ChildItem -Directory -LiteralPath $packages | ForEach-Object {
  Join-Path $_.FullName '.lake/build/lib/lean'
} | Where-Object { Test-Path -LiteralPath $_ }
$env:LEAN_PATH = (@($out) + @($libs)) -join [IO.Path]::PathSeparator
Push-Location lean
try {
  foreach ($m in 'Task99Arithmetic','Task99CountCore','Task99Certificate','Task99Grid',
                 'Task99Sieve','Task99Count','Task99CountRun','Task99CountRegression') {
    & $exe -j1 -M3072 -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
    if ($LASTEXITCODE -ne 0) { throw "编译失败 $m" }
  }
} finally { Pop-Location }
python -B scripts/bench_task99_count.py --lean $exe --mode runtime --limit 1000000
python -B scripts/bench_task99_count.py --lean $exe --mode kernel --limit 2
python -B scripts/bench_task99_count.py --lean $exe --mode checkpoints --limit 3
```

逐段模式会输出证明目录，每个通过的端点都有 `PROGRESS covered=...` 和一个对应的 `.olean` 文件。要从 3 续算到 4，请把下面的路径替换为刚才生成的实际文件路径。同一目录中的前置证明也须保留。

```powershell
python -B scripts/bench_task99_count.py --lean $exe --mode checkpoints --limit 4 --resume-from '.local/task99-cert-目录名/VerifiedTo3.olean'
```

## 回归结果与适用范围

回归用例验证三项行为。默认段长下能读出整数 4 的筛标记，首个真实跳点为 `(2, 2)`，把模数 7 的真实累计贡献清零时核验会失败。

在目标仓库的独立检出中，以上 8 个 Lean 模块均从源码编译通过。默认段长下普通执行核验到 1,000,000，耗时 7.94 秒，作业峰值提交量 451.4 MiB。内核对上限 2 合并核验全部 47 个模数，耗时 16.50 秒。

五分钟断点测试以 $10^{13}$ 为目标，从端点 4 开始，依次完成 5 至 9，300.25 秒触及时限，作业峰值提交量为 4,059.6 MiB。随后在新进程中成功导入端点 9 的证明。既有网格证明覆盖到 8,192，全范围证明仍待完成。
