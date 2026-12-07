import Init

namespace GoldbachResearch.Task99

/-- 用一个二进制指数和两个整数尾数包住剩余类的精确乘积。 -/
structure ProductBox where
  lower : Nat
  upper : Nat
  exponent : Nat

abbrev scale : Nat := 10000000000
abbrev scaledRadius : Nat := 17450000000

def ProductBox.logLower (b : ProductBox) : Nat := (b.lower.log2 + b.exponent) * 6931471803
def ProductBox.logUpper (b : ProductBox) : Nat := (b.upper.log2 + b.exponent + 1) * 6931471808

/-- 左端累计量下界和右端累计量上界均按十进制定点尺度给出。 -/
def massWindowOK (leftLower rightUpper d l r : Nat) : Bool :=
  let radius := (scaledRadius * d) ^ 2
  decide ((rightUpper * d - l * scale) ^ 2 ≤ radius * l ∧
    (r * scale - leftLower * d) ^ 2 ≤ radius * r)

/-- 从奇数候选开始试除，越过平方根或找到因子时立即返回。 -/
def trialOdd (n : Nat) : Nat → Nat → Nat
  | 0, _ => n
  | fuel+1, k => if n < k*k then n else if k ∣ n then k else trialOdd n fuel (k+2)

def trialFactor (n : Nat) : Nat :=
  if 2 ∣ n then 2 else trialOdd n (n.sqrt+1) 3

/-- 已知一个素因子后，除尽它即可判断当前整数是否只含这个素因子。 -/
def purePower (p n : Nat) : Bool :=
  if n = 1 then true else
  if _h : 0 < n ∧ 1 < p ∧ p ∣ n then purePower p (n/p) else false
termination_by n
decreasing_by exact Nat.div_lt_self _h.1 _h.2.1

def decodeFactor (p n : Nat) : Nat :=
  if n ≤ 1 then 1 else if p = 0 then n else if purePower p n then p else 1

def directWeight (n : Nat) : Nat := decodeFactor (trialFactor n) n

/-- 把分段内每个 p 的倍数标上一个素因子。段首之前的倍数跳过。 -/
def markMultiples (base p : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, arr => arr
  | count + 1, t, arr =>
    let marked := if base ≤ p * t then arr.setIfInBounds (p * t - base) p else arr
    markMultiples base p count (t + 1) marked

def markPrime (base size p : Nat) (arr : Array Nat) : Array Nat :=
  let first := max p (base / p)
  let stop := (base + size - 1) / p + 1
  markMultiples base p (stop - first) first arr

/-- 按升序原地标记，运行时使用标准库的尾递归折叠。 -/
def sieveDivisors (base size count : Nat) : Array Nat :=
  count.fold (fun k _ prev =>
    let p := k+1
    if 1 < p ∧ trialFactor p = p then markPrime base size p prev else prev)
    (Array.replicate size 0)

/-- 只保留素因子表，段内查询时就地解码。 -/
def blockWeight (base size : Nat) (divisors : Array Nat) (n : Nat) : Nat :=
  if base ≤ n ∧ n < base + size then
    decodeFactor (divisors[n-base]?.getD 0) n
  else directWeight n

end GoldbachResearch.Task99
