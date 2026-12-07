import Task99CountCore

open GoldbachResearch.Task99.Count

private def reportLine (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

/-- 每次输出的端点都已由全部 47 个模数完成，计时器可以安全地在段间或段中停止。 -/
private def run (limit blockSize : Nat) : Nat → Nat → Totals → Nat → IO UInt32
  | 0, left, _, _ => do
    if limit ≤ left then
      reportLine s!"PASS limit={limit}"
      return 0
    reportLine s!"INCOMPLETE covered={left}"
    return 1
  | fuel+1, left, totals, lastReport => do
    if limit ≤ left then
      reportLine s!"PASS limit={limit}"
      return 0
    let width := min blockSize (limit-left)
    match advanceChunk left width totals with
    | none =>
      reportLine s!"CHECK_FAILED covered={left} right={left+width}"
      return 1
    | some next =>
      let right := left+width
      let now ← IO.monoMsNow
      if left = 1 || now-lastReport ≥ 10000 || right = limit then
        reportLine s!"PROGRESS covered={right}"
        run limit blockSize fuel right next now
      else
        run limit blockSize fuel right next lastReport

def main (args : List String) : IO UInt32 := do
  let parsed := match args with
    | [h] => h.toNat?.map (fun limit => (limit, 65536))
    | [h, b] => h.toNat?.bind (fun limit => b.toNat?.map (limit, ·))
    | _ => none
  let some (limit, width) := parsed | do
    IO.eprintln "用法：lean --run Task99CountRun.lean <上限> [正整数段长]"
    return 2
  if width = 0 then
    IO.eprintln "段长必须为正整数"
    return 2
  reportLine s!"START limit={limit} block={width}"
  run limit width ((limit-1)/width+1) 1 initial (← IO.monoMsNow)
