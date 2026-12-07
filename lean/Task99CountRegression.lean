import Task99Count

open GoldbachResearch.Task99 GoldbachResearch.Task99.Count

/-- 从标记规则读取整数 4，无须让内核执行整段数组写入。 -/
example : (markPrime 2 65536 2 (Array.replicate 65536 0))[2]? = some 2 := by
  exact (lookup_markPrime (base := 2) (size := 65536) (p := 2) (n := 4)
    (by decide) (by decide) (by decide) _ (Array.size_replicate ..)).trans (by decide)

-- 默认物理段首个真实跳点必须是素数 2。
set_option maxRecDepth 4096 in
example : (((makeIndex 1 65536)[0]?.getD []).head?) = some (2, 2) := by
  rw [makeIndex_eq_pointwise]
  decide +kernel

/-- 把一次真实贡献错误地清零，会被局部证书的状态等式拒绝。 -/
example : modulusStep 7 1 1 #[] ≠ some (Array.replicate 7 ({} : Mass)) := by
  decide +kernel
