import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace GoldbachResearch.Task99

/-- 素数幂贡献底数，其余自然数贡献乘法单位元。 -/
def factor (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else
  let p := n.minFac
  if p = n then p else if p ^ Nat.log p n = n then p else 1

theorem factor_eq (n : ℕ) : factor n = if IsPrimePow n then n.minFac else 1 := by
  by_cases hn : n ≤ 1
  · have hnp : ¬ IsPrimePow n := fun h => by have := h.two_le; omega
    simp [factor, hn, hnp]
  have hp := Nat.minFac_prime (n := n) (by omega)
  by_cases hprime : n.minFac = n
  · have hpp : IsPrimePow n := hprime ▸ hp.isPrimePow
    simp [factor, hn, hprime, hpp]
  have hiff : IsPrimePow n ↔ n.minFac ^ Nat.log n.minFac n = n := by
    constructor
    · intro h
      obtain ⟨p, k, hpr, hk, rfl⟩ := (isPrimePow_nat_iff n).mp h
      rw [hpr.pow_minFac hk.ne', Nat.log_pow hpr.one_lt]
    · intro he
      refine (isPrimePow_nat_iff n).mpr ⟨n.minFac, Nat.log n.minFac n, hp, ?_, he⟩
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at he
      omega
  simp [factor, hn, hprime, hiff]

theorem factor_pos (n : ℕ) : 0 < factor n := by
  rw [factor_eq]
  split
  · exact Nat.minFac_pos _
  · decide

theorem log_factor (n : ℕ) :
    Real.log (factor n : ℝ) = ArithmeticFunction.vonMangoldt n := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  by_cases h : IsPrimePow n <;> simp [factor_eq, h]

/-- 用一个二进制指数和两个整数尾数包住剩余类的精确乘积。 -/
structure ProductBox where
  lower : ℕ
  upper : ℕ
  exponent : ℕ

def ProductBox.contains (b : ProductBox) (p : ℕ) : Prop :=
  0 < b.lower ∧ b.lower * 2 ^ b.exponent ≤ p ∧ p ≤ b.upper * 2 ^ b.exponent

def ProductBox.one : ProductBox := ⟨1, 1, 0⟩

theorem ProductBox.one_contains : ProductBox.one.contains 1 := by
  norm_num [ProductBox.contains, ProductBox.one]

/-- 乘积过大时同时移去 48 位，对上下界分别向外取整。 -/
def ProductBox.mul (b : ProductBox) (f : ℕ) : ProductBox :=
  let l := b.lower * f
  let u := b.upper * f
  if 2 ^ 112 ≤ l then ⟨l / 2 ^ 48, u / 2 ^ 48 + 1, b.exponent + 48⟩
  else ⟨l, u, b.exponent⟩

theorem ProductBox.contains_mul {b : ProductBox} {p f : ℕ}
    (h : b.contains p) (hf : 0 < f) : (b.mul f).contains (p * f) := by
  obtain ⟨hl, hlo, hhi⟩ := h
  have h₁ : b.lower * f * 2 ^ b.exponent ≤ p * f := by
    simpa only [Nat.mul_right_comm] using Nat.mul_le_mul_right f hlo
  have h₂ : p * f ≤ b.upper * f * 2 ^ b.exponent := by
    simpa only [Nat.mul_right_comm] using Nat.mul_le_mul_right f hhi
  dsimp only [ProductBox.mul]
  split
  · rename_i hsize
    refine ⟨Nat.div_pos ((by norm_num : 2 ^ 48 ≤ 2 ^ 112).trans hsize) (by decide), ?_, ?_⟩
    · dsimp only
      rw [pow_add, ← Nat.mul_assoc, Nat.mul_right_comm]
      exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans h₁
    · dsimp only
      rw [pow_add, ← Nat.mul_assoc, Nat.mul_right_comm]
      apply h₂.trans
      apply Nat.mul_le_mul_right
      simpa only [Nat.add_mul, Nat.one_mul] using
        (Nat.lt_div_mul_add (a := b.upper * f) (by decide : 0 < 2 ^ 48)).le
  · exact ⟨Nat.mul_pos hl hf, h₁, h₂⟩

def classProduct (q a n : ℕ) : ℕ :=
  ∏ k ∈ Finset.range (n + 1) with k % q = a % q, factor k

theorem log_classProduct (q a n : ℕ) :
    Real.log (classProduct q a n : ℝ) =
      ∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k := by
  rw [classProduct, Nat.cast_prod, Real.log_prod]
  · simp_rw [log_factor]
  · intro k _
    exact_mod_cast (factor_pos k).ne'

theorem classProduct_succ (q a n : ℕ) :
    classProduct q a (n + 1) =
      classProduct q a n * (if (n + 1) % q = a % q then factor (n + 1) else 1) := by
  simp only [classProduct, Finset.prod_filter, Finset.prod_range_succ]

theorem classProduct_before {q a n : ℕ} (ha : a < q) (hn : n < a) :
    classProduct q a n = 1 := by
  apply Finset.prod_eq_one
  intro k hk
  obtain ⟨hk, hm⟩ := Finset.mem_filter.mp hk
  have hkn := Finset.mem_range.mp hk
  have hka : k < a := by omega
  rw [Nat.mod_eq_of_lt (hka.trans ha), Nat.mod_eq_of_lt ha] at hm
  omega

/-- 在同一剩余类的两个相邻候选点之间，精确乘积保持恒定。 -/
theorem classProduct_between {q a u n : ℕ} (hu : u % q = a % q) (hun : u ≤ n)
    (hn : n < u + q) : classProduct q a n = classProduct q a u := by
  induction n, hun using Nat.le_induction with
  | base => rfl
  | succ k huk ih =>
    rw [classProduct_succ, ite_eq_right, Nat.mul_one]
    · exact ih (by omega)
    · intro hk
      have hd : q ∣ k + 1 - u := Nat.ModEq.dvd' (show Nat.ModEq q u (k + 1) from hu.trans hk.symm)
      have := Nat.le_of_dvd (by omega : 0 < k + 1 - u) hd
      omega

private abbrev scale : ℕ := 10000000000
private abbrev scaledRadius : ℕ := 17450000000

def ProductBox.logLower (b : ProductBox) : ℕ := (b.lower.log2 + b.exponent) * 6931471803
def ProductBox.logUpper (b : ProductBox) : ℕ := (b.upper.log2 + b.exponent + 1) * 6931471808

theorem ProductBox.log_bounds {b : ProductBox} {p : ℕ} (h : b.contains p) :
    (b.logLower : ℝ) ≤ scale * Real.log (p : ℝ) ∧
    scale * Real.log (p : ℝ) ≤ (b.logUpper : ℝ) := by
  obtain ⟨hl, hlo, hhi⟩ := h
  have hp : 0 < p := lt_of_lt_of_le (Nat.mul_pos hl (by positivity)) hlo
  have hpowLo : 2 ^ (b.lower.log2 + b.exponent) ≤ p := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ ((Nat.le_log2 hl.ne').mp le_rfl)).trans hlo
  have hpowHi : p ≤ 2 ^ (b.upper.log2 + b.exponent + 1) := by
    rw [show b.upper.log2 + b.exponent + 1 = (b.upper.log2 + 1) + b.exponent by omega, pow_add]
    apply hhi.trans
    apply Nat.mul_le_mul_right
    have hu : 0 < b.upper := by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at hhi
      omega
    exact (lt_of_not_ge (fun hle => (Nat.not_succ_le_self _)
      ((Nat.le_log2 hu.ne').mpr hle))).le
  have h₁ := Real.log_le_log (x := (2 : ℝ) ^ (b.lower.log2 + b.exponent)) (by positivity)
    (show (2 : ℝ) ^ (b.lower.log2 + b.exponent) ≤ (p : ℝ) by exact_mod_cast hpowLo)
  have h₂ := Real.log_le_log (by exact_mod_cast hp : 0 < (p : ℝ))
    (show (p : ℝ) ≤ (2 : ℝ) ^ (b.upper.log2 + b.exponent + 1) by exact_mod_cast hpowHi)
  rw [Real.log_pow] at h₁ h₂
  have hlo₂ := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) (b.lower.log2 + b.exponent))
  have hhi₂ := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α := ℝ) (b.upper.log2 + b.exponent + 1))
  constructor
  · unfold ProductBox.logLower
    push_cast
    push_cast at hlo₂ h₁
    norm_num [scale] at *
    linarith
  · unfold ProductBox.logUpper
    push_cast
    push_cast at hhi₂ h₂
    norm_num [scale] at *
    linarith

/-- 用右端乘积的上界检查左端的正偏差，用左端乘积的下界检查右端的负偏差。 -/
def ProductBox.windowOK (left right : ProductBox) (d l r : ℕ) : Bool :=
  let radius := (scaledRadius * d) ^ 2
  decide ((right.logUpper * d - l * scale) ^ 2 ≤ radius * l ∧
    (r * scale - left.logLower * d) ^ 2 ≤ radius * r)

def ProductBox.segmentOK (b : ProductBox) (d l r : ℕ) : Bool := b.windowOK b d l r

private theorem le_of_diff_sq {a b c n : ℕ} (h : (a - b) ^ 2 ≤ c ^ 2 * n) :
    (a : ℝ) ≤ b + c * Real.sqrt n := by
  by_cases hle : a ≤ b
  · exact (Nat.cast_le.mpr hle).trans (le_add_of_nonneg_right (by positivity))
  have hs : ((a - b : ℕ) : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * n := by exact_mod_cast h
  rw [Nat.cast_sub (by omega : b ≤ a), ← Real.sq_sqrt (n.cast_nonneg (α := ℝ)), ← mul_pow] at hs
  have hd : (0 : ℝ) ≤ a - (b : ℝ) := sub_nonneg.mpr (by exact_mod_cast (by omega : b ≤ a))
  linarith only [(sq_le_sq₀ hd (by positivity : (0 : ℝ) ≤ c * Real.sqrt n)).mp hs]

/-- 两端精确乘积夹住区间内的乘积时，通过一次端点检查即可覆盖整个闭区间。 -/
theorem ProductBox.bound_between {left right : ProductBox} {lo p hi d l n r : ℕ}
    (hleft : left.contains lo) (hright : right.contains hi) (hlp : lo ≤ p) (hpr : p ≤ hi)
    (hd : 0 < d) (hl : l ≤ n) (hr : n ≤ r) (hc : left.windowOK right d l r = true) :
    |Real.log (p : ℝ) - (n : ℝ) / d| ≤ 1.745 * Real.sqrt (n : ℝ) := by
  obtain ⟨hu, hv⟩ := of_decide_eq_true hc
  have hposLo : 0 < lo := (Nat.mul_pos hleft.1 (by positivity)).trans_le hleft.2.1
  have hpos : 0 < p := hposLo.trans_le hlp
  have hlo := (log_bounds hleft).1.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (x := (lo : ℝ)) (y := (p : ℝ)) (by exact_mod_cast hposLo)
      (by exact_mod_cast hlp)) (by positivity))
  have hhi := (mul_le_mul_of_nonneg_left
    (Real.log_le_log (x := (p : ℝ)) (y := (hi : ℝ)) (by exact_mod_cast hpos)
      (by exact_mod_cast hpr)) (by positivity)).trans
      (log_bounds hright).2
  norm_num [scale] at hlo hhi
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hlog := Real.log_nonneg (by exact_mod_cast hpos : (1 : ℝ) ≤ p)
  have huR := le_of_diff_sq hu
  have hvR := le_of_diff_sq hv
  norm_num [scale, scaledRadius] at huR hvR
  have hupper : Real.log (p : ℝ) - 1.745 * Real.sqrt l ≤ (l : ℝ) / d := by
    apply (le_div_iff₀ hdR).2
    nlinarith only [huR, mul_le_mul_of_nonneg_right hhi hdR.le]
  have hlower : (r : ℝ) / d ≤ Real.log (p : ℝ) + 1.745 * Real.sqrt r := by
    apply (div_le_iff₀ hdR).2
    nlinarith only [hvR, mul_le_mul_of_nonneg_right hlo hdR.le]
  have hln : (l : ℝ) ≤ n := by exact_mod_cast hl
  have hnr : (n : ℝ) ≤ r := by exact_mod_cast hr
  apply abs_le.mpr
  constructor
  · suffices hn : (n : ℝ) ≤ (Real.log (p : ℝ) + 1.745 * Real.sqrt n) * d by
      linarith only [(div_le_iff₀ hdR).mpr hn]
    have hnsq := Real.sq_sqrt (n.cast_nonneg (α := ℝ))
    by_cases hsmall : Real.sqrt n ≤ 1.745 * d
    · nlinarith only [hnsq, mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg (n : ℝ)),
        mul_nonneg hlog hdR.le]
    · have hdiff : 0 ≤ Real.sqrt r + Real.sqrt n - 1.745 * d := by
        linarith only [hsmall, Real.sqrt_nonneg (r : ℝ)]
      nlinarith only [hnsq, Real.sq_sqrt (r.cast_nonneg (α := ℝ)), (div_le_iff₀ hdR).mp hlower,
        mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hnr)) hdiff]
  · linarith only [hupper, div_le_div_of_nonneg_right hln hdR.le, Real.sqrt_le_sqrt hln]

theorem ProductBox.bound_inside {b : ProductBox} {p d l n r : ℕ} (hp : b.contains p)
    (hd : 0 < d) (hl : l ≤ n) (hr : n ≤ r) (hc : b.segmentOK d l r = true) :
    |Real.log (p : ℝ) - (n : ℝ) / d| ≤ 1.745 * Real.sqrt (n : ℝ) :=
  ProductBox.bound_between hp hp le_rfl le_rfl hd hl hr hc

def boundAt (q a n : ℕ) : Prop :=
  |(∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) -
    (n : ℝ) / (q.totient : ℝ)| ≤ 1.745 * Real.sqrt (n : ℝ)

theorem classProduct_mono (q a : ℕ) : Monotone (classProduct q a) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [classProduct_succ]
  split
  · exact Nat.le_mul_of_pos_right _ (factor_pos _)
  · simp

/-- 非素数幂的权重为一，可以直接复用原来的上下界。 -/
def ProductBox.update (b : ProductBox) (f : ℕ) : ProductBox := if f = 1 then b else b.mul f

theorem ProductBox.contains_update {b : ProductBox} {p f : ℕ}
    (h : b.contains p) (hf : 0 < f) : (b.update f).contains (p * f) := by
  by_cases he : f = 1
  · simpa [update, he] using h
  · simpa [update, he] using ProductBox.contains_mul h hf

/-- 在长度为 2^h 的候选因子区间中寻找最小因子，超过平方根的整段直接跳过。 -/
private def firstDivisor (n : ℕ) : ℕ → ℕ → ℕ
  | 0, u => if u * u ≤ n ∧ u ∣ n then u else 0
  | h + 1, u => if n < u * u then 0 else
    let left := firstDivisor n h u
    if left = 0 then firstDivisor n h (u + 2 ^ h) else left

private theorem firstDivisor_none {n : ℕ} (h u : ℕ)
    (hn : ∀ k, u ≤ k → k < u + 2 ^ h → k * k ≤ n → ¬ k ∣ n) :
    firstDivisor n h u = 0 := by
  induction h generalizing u with
  | zero =>
    rw [firstDivisor, ite_eq_right]
    exact fun hc => hn u le_rfl (by simp) hc.1 hc.2
  | succ h ih =>
    rw [firstDivisor]
    split
    · rfl
    · rw [pow_succ, Nat.mul_two] at hn
      have hleft := ih u (fun k hl hr => hn k hl (by omega))
      rw [hleft, ite_eq_left rfl]
      exact ih _ (fun k hl hr => hn k (by omega) (by omega))

private theorem firstDivisor_first {n p : ℕ} (hp : 2 ≤ p) (hsq : p * p ≤ n) (hd : p ∣ n)
    (hm : ∀ k, 2 ≤ k → k < p → ¬ k ∣ n) (h u : ℕ) (hu : 2 ≤ u)
    (hl : u ≤ p) (hr : p < u + 2 ^ h) : firstDivisor n h u = p := by
  induction h generalizing u with
  | zero =>
    have heq : u = p := by simp at hr; omega
    simp [firstDivisor, heq, hsq, hd]
  | succ h ih =>
    have hu2 := (Nat.mul_le_mul hl hl).trans hsq
    rw [firstDivisor, ite_eq_right (Nat.not_lt.mpr hu2)]
    rw [pow_succ, Nat.mul_two] at hr
    by_cases hhalf : p < u + 2 ^ h
    · have found := ih u hu hl hhalf
      simp only [found, ite_eq_right (by omega : p ≠ 0)]
    · have hempty := firstDivisor_none (n := n) h u (fun k hlow hhigh _ => hm k (by omega) (by omega))
      simp only [hempty, ite_true]
      exact ih _ (by omega) (by omega) (by omega)

/-- 小数和有小素因子的数使用原权重，其余数通过二分查找因子，限制试除的调用层数。 -/
def balancedFactor (n : ℕ) : ℕ :=
  if n < 65536 ∨ n.gcd 614889782588491410 ≠ 1 then factor n else
  let p := firstDivisor n (n.sqrt.log2 + 1) 2
  if p = 0 then n else if p ^ Nat.log p n = n then p else 1

theorem balancedFactor_eq (n : ℕ) : balancedFactor n = factor n := by
  unfold balancedFactor
  split
  · rfl
  · rename_i hlarge
    have hn : 1 < n := by omega
    by_cases hp : n.Prime
    · have hnone := firstDivisor_none (n := n) (n.sqrt.log2 + 1) 2 (by
        intro k hk _ hsq hd
        have hle := Nat.minFac_le_of_dvd hk hd
        rw [hp.minFac_eq] at hle
        nlinarith only [hk, hle, hsq])
      simp [hnone, factor, Nat.not_le.mpr hn, hp.minFac_eq]
    · have hpr := Nat.minFac_prime (n := n) (by omega)
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hp
      have hsqrt := Nat.le_sqrt'.mpr hsq
      have hspos : n.sqrt ≠ 0 := by have := hpr.two_le; omega
      have hcap : n.sqrt < 2 ^ (n.sqrt.log2 + 1) := (Nat.log2_lt hspos).mp (by omega)
      have hfound := firstDivisor_first hpr.two_le (by simpa [sq] using hsq) (Nat.minFac_dvd n)
        (fun k hk hlt hd => (Nat.not_le.mpr hlt) (Nat.minFac_le_of_dvd hk hd))
        (n.sqrt.log2 + 1) 2 le_rfl hpr.two_le (by omega)
      have hne : n.minFac ≠ n := fun he => hp (he ▸ hpr)
      simp [hfound, factor, Nat.not_le.mpr hn, hne, hpr.ne_zero]

/-- 合并两段的乘积区间。下界尾数超过 97 位时移去低位，上下界分别向外取整。 -/
def ProductBox.join (a b : ProductBox) : ProductBox :=
  let lo := a.lower * b.lower
  let hi := a.upper * b.upper
  let e := a.exponent + b.exponent
  let shift := lo.log2 - 96
  if shift = 0 then ⟨lo, hi, e⟩
  else ⟨lo / 2 ^ shift, hi / 2 ^ shift + 1, e + shift⟩

theorem ProductBox.contains_join {a b : ProductBox} {x y : ℕ}
    (hx : a.contains x) (hy : b.contains y) : (a.join b).contains (x * y) := by
  obtain ⟨ha, ha₁, ha₂⟩ := hx
  obtain ⟨hb, hb₁, hb₂⟩ := hy
  have hpos := Nat.mul_pos ha hb
  have hlo : a.lower * b.lower * 2 ^ (a.exponent + b.exponent) ≤ x * y := by
    simpa only [pow_add, Nat.mul_mul_mul_comm] using Nat.mul_le_mul ha₁ hb₁
  have hhi : x * y ≤ a.upper * b.upper * 2 ^ (a.exponent + b.exponent) := by
    simpa only [pow_add, Nat.mul_mul_mul_comm] using Nat.mul_le_mul ha₂ hb₂
  dsimp only [ProductBox.join]
  split
  · exact ⟨hpos, hlo, hhi⟩
  · let s := (a.lower * b.lower).log2 - 96
    have hpow : 2 ^ s ≤ a.lower * b.lower := (Nat.le_log2 hpos.ne').mp (Nat.sub_le _ _)
    refine ⟨Nat.div_pos hpow (by positivity), ?_, ?_⟩
    · dsimp only
      rw [pow_add, ← Nat.mul_assoc, Nat.mul_right_comm]
      exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans hlo
    · dsimp only
      rw [pow_add, ← Nat.mul_assoc, Nat.mul_right_comm]
      apply hhi.trans
      apply Nat.mul_le_mul_right
      simpa only [Nat.add_mul, Nat.one_mul] using
        (Nat.lt_div_mul_add (a := a.upper * b.upper) (by positivity : 0 < 2 ^ s)).le

private def beforePoint (limit u : ℕ) := min limit (u - 1)

private theorem pointStep {q a u : ℕ} (hu : 0 < u) (hm : u % q = a % q) :
    classProduct q a u = classProduct q a (u - 1) * factor u := by
  have h := classProduct_succ q a (u - 1)
  rwa [Nat.sub_add_cancel hu, ite_eq_left hm] at h

private theorem doubleSpan (u q h : ℕ) :
    u + 2 ^ (h + 1) * q = u + 2 ^ h * q + 2 ^ h * q := by
  rw [pow_succ, Nat.mul_two, Nat.add_mul, Nat.add_assoc]

/-- 一个叶子对应一个候选整数；内部结点合并相邻的两个等长区段。 -/
private def spanBox (w : ℕ → ℕ) (q limit : ℕ) : ℕ → ℕ → ProductBox
  | 0, u => if limit < u then ProductBox.one else ⟨w u, w u, 0⟩
  | h + 1, u => if limit < u then ProductBox.one else
    (spanBox w q limit h u).join (spanBox w q limit h (u + 2 ^ h * q))

private theorem emptySpan {q a limit u : ℕ} (h : ℕ) (hu : limit < u) :
    classProduct q a (beforePoint limit (u + 2 ^ h * q)) =
      classProduct q a (beforePoint limit u) * 1 := by
  simp [beforePoint, min_eq_left (by omega : limit ≤ u - 1),
    min_eq_left (by omega : limit ≤ u + 2 ^ h * q - 1)]

private theorem spanBox_spec {w : ℕ → ℕ} (hw : ∀ k, w k = factor k)
    {q a limit : ℕ} (hq : 0 < q) (h u : ℕ) (hu : 0 < u) (hm : u % q = a % q) :
    ∃ v, (spanBox w q limit h u).contains v ∧
      classProduct q a (beforePoint limit (u + 2 ^ h * q)) =
        classProduct q a (beforePoint limit u) * v := by
  induction h generalizing u with
  | zero =>
    by_cases he : limit < u
    · exact ⟨1, by simpa [spanBox, he] using ProductBox.one_contains, emptySpan 0 he⟩
    · refine ⟨factor u, ?_, ?_⟩
      · simp [spanBox, he, hw, ProductBox.contains, factor_pos]
      · simp only [pow_zero, Nat.one_mul, beforePoint, min_eq_right (by omega : u - 1 ≤ limit)]
        rw [classProduct_between hm (le_min (by omega) (by omega)) (by have := min_le_right limit (u + q - 1); omega)]
        exact pointStep hu hm
  | succ h ih =>
    by_cases he : limit < u
    · exact ⟨1, by simpa [spanBox, he] using ProductBox.one_contains, emptySpan (h + 1) he⟩
    · obtain ⟨x, hx, hleft⟩ := ih u hu hm
      obtain ⟨y, hy, hright⟩ := ih (u + 2 ^ h * q) (by omega) (by simpa using hm)
      refine ⟨x * y, by simpa [spanBox, he] using ProductBox.contains_join hx hy, ?_⟩
      rw [doubleSpan, hright, hleft, Nat.mul_assoc]

private def checkWindow (w : ℕ → ℕ) (q d limit h u : ℕ) (b : ProductBox) : Bool :=
  (b.update (w u)).windowOK (b.join (spanBox w q limit h u)) d u
    (beforePoint limit (u + 2 ^ h * q))

private theorem checkWindow_sound {w : ℕ → ℕ} (hw : ∀ k, w k = factor k)
    {q a limit n h u : ℕ} {b : ProductBox} (hq : 0 < q) (hu : 0 < u)
    (hm : u % q = a % q) (hp : b.contains (classProduct q a (beforePoint limit u)))
    (hc : checkWindow w q q.totient limit h u b = true)
    (hn : u ≤ n) (hl : n ≤ limit) (hr : n < u + 2 ^ h * q) : boundAt q a n := by
  obtain ⟨v, hv, he⟩ := spanBox_spec hw hq h u hu hm
  have left : (b.update (w u)).contains (classProduct q a u) := by
    rw [hw, pointStep hu hm]
    rw [beforePoint, min_eq_right (by omega : u - 1 ≤ limit)] at hp
    exact ProductBox.contains_update hp (factor_pos _)
  have right := ProductBox.contains_join hp hv
  rw [← he] at right
  have hend : n ≤ beforePoint limit (u + 2 ^ h * q) := le_min hl (by omega)
  unfold boundAt
  rw [← log_classProduct]
  exact ProductBox.bound_between left right (classProduct_mono q a hn)
    (classProduct_mono q a hend) (Nat.totient_pos.mpr hq) hn hend hc

/-- 对整数窗口宽度直接比较平方，避免让归约器在每个结点重新求平方根。 -/
def windowFits (count q d u : ℕ) : Bool :=
  let width := count * q
  (8 * width).ble u && ((2 * width) ^ 2).ble (d ^ 2 * u)

/-- 大区段对半分；宽度已合适时，用两端的乘积界覆盖整个区段。 -/
private def checkDyadic (w : ℕ → ℕ) (q d limit : ℕ) : ℕ → ℕ → ProductBox → Bool
  | 0, u, b => if limit < u then true else checkWindow w q d limit 0 u b
  | h + 1, u, b => if limit < u then true else
    if windowFits (2 ^ (h + 1)) q d u then checkWindow w q d limit (h + 1) u b else
    checkDyadic w q d limit h u b &&
      checkDyadic w q d limit h (u + 2 ^ h * q) (b.join (spanBox w q limit h u))

private theorem checkDyadic_sound {w : ℕ → ℕ} (hw : ∀ k, w k = factor k)
    {q a limit n : ℕ} (hq : 0 < q) (h u : ℕ) (b : ProductBox) (hu : 0 < u)
    (hm : u % q = a % q) (hp : b.contains (classProduct q a (beforePoint limit u)))
    (hc : checkDyadic w q q.totient limit h u b = true)
    (hn : u ≤ n) (hl : n ≤ limit) (hr : n < u + 2 ^ h * q) : boundAt q a n := by
  induction h generalizing u b with
  | zero =>
    rw [checkDyadic, ite_eq_right (by omega)] at hc
    exact checkWindow_sound hw hq hu hm hp hc hn hl hr
  | succ h ih =>
    rw [checkDyadic, ite_eq_right (by omega)] at hc
    split at hc
    · exact checkWindow_sound hw hq hu hm hp hc hn hl hr
    · obtain ⟨hleft, hright⟩ := Bool.and_eq_true_iff.mp hc
      by_cases he : n < u + 2 ^ h * q
      · exact ih u b hu hm hp hleft hn he
      · obtain ⟨v, hv, hprod⟩ := spanBox_spec hw hq h u hu hm
        have hb := ProductBox.contains_join hp hv
        rw [← hprod] at hb
        rw [doubleSpan] at hr
        exact ih _ _ (by omega) (by simpa using hm) hb hright (by omega) hr

/-- 第 q 项是 φ(q)。等式由下一个引理对每一项逐一核验。 -/
private def totientsTo100 : Array ℕ :=
  #[0, 1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, 12, 6, 8, 8, 16,
    6, 18, 8, 12, 10, 22, 8, 20, 12, 18, 12, 28, 8, 30, 16, 20, 16, 24,
    12, 36, 18, 24, 16, 40, 12, 42, 20, 24, 22, 46, 16, 42, 20, 32, 24, 52,
    18, 40, 24, 36, 28, 58, 16, 60, 30, 36, 32, 48, 20, 66, 32, 44, 24, 70,
    24, 72, 36, 40, 36, 60, 24, 78, 32, 54, 40, 82, 24, 64, 42, 56, 40, 88,
    24, 72, 44, 60, 46, 72, 32, 96, 42, 60, 40]

def certifiedTotient (q : ℕ) : ℕ :=
  if q ≤ 100 then totientsTo100[q]?.getD 0 else q.totient

private theorem certifiedTotient_eq (q : ℕ) : certifiedTotient q = q.totient := by
  by_cases h : q ≤ 100
  · interval_cases q <;> as_aux_lemma => decide +kernel
  · simp [certifiedTotient, h]

def checkBalancedClass (w : ℕ → ℕ) (limit height q a : ℕ) : Bool :=
  let d := certifiedTotient q
  ProductBox.one.segmentOK d 1 (min limit (a - 1)) &&
    checkDyadic w q d limit height a ProductBox.one

theorem checkBalancedClass_sound {w : ℕ → ℕ} (hw : ∀ k, w k = factor k)
    {limit height q a n : ℕ} (hq : 1 < q) (ha : a < q) (hcop : a.Coprime q)
    (hn : 1 ≤ n) (hl : n ≤ limit) (hs : limit < 2 ^ height * q)
    (hc : checkBalancedClass w limit height q a = true) : boundAt q a n := by
  have hap : 0 < a := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hcop
    omega
  simp only [checkBalancedClass, certifiedTotient_eq, Bool.and_eq_true] at hc
  obtain ⟨hfirst, hrest⟩ := hc
  by_cases he : n < a
  · unfold boundAt
    rw [← log_classProduct, classProduct_before ha he]
    exact ProductBox.bound_inside ProductBox.one_contains (Nat.totient_pos.mpr (by omega))
      hn (le_min hl (by omega)) hfirst
  · have hb : ProductBox.one.contains (classProduct q a (beforePoint limit a)) := by
      rw [classProduct_before ha (by have := min_le_right limit (a - 1); unfold beforePoint; omega)]
      exact ProductBox.one_contains
    exact checkDyadic_sound hw (by omega) height a _ hap rfl hb hrest (by omega) hl (by omega)

def checkBalancedAll (w : ℕ → ℕ) (limit height : ℕ) : Bool :=
  (List.range 101).all fun q => if 5 < q ∧ Odd q then
    (List.range q).all fun a => if a.Coprime q then checkBalancedClass w limit height q a else true
    else true

theorem checkBalancedAll_sound {w : ℕ → ℕ} (hw : ∀ k, w k = factor k) {limit height : ℕ}
    (hs : limit < 2 ^ height * 7) (hc : checkBalancedAll w limit height = true)
    (q a n : ℕ) (h5 : 5 < q) (h100 : q ≤ 100) (ho : Odd q) (ha : a < q)
    (hcop : a.Coprime q) (hn : 1 ≤ n) (hl : n ≤ limit) : boundAt q a n := by
  have hm := List.all_eq_true.mp hc q (List.mem_range.mpr (by omega))
  rw [ite_eq_left ⟨h5, ho⟩] at hm
  have hclass := List.all_eq_true.mp hm a (List.mem_range.mpr ha)
  rw [ite_eq_left hcop] at hclass
  have h7 : 7 ≤ q := by obtain ⟨k, hk⟩ := ho; omega
  exact checkBalancedClass_sound hw (by omega) ha hcop hn hl
    (hs.trans_le (Nat.mul_le_mul_left _ h7)) hclass

set_option maxRecDepth 4096 in
private theorem fullRangeCheck : checkBalancedAll balancedFactor (10 ^ 13) 41 = true := by
  decide +kernel

end GoldbachResearch.Task99

theorem Conjectures.Cuts.Taske136ca2f49e6ecaaeabefe9c : (∀ (x1 x2 x3 : ℕ), (5 : ℕ) < x1 → x1 ≤ (100 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (1 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (13 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ 1.745 * √↑x3) := by
  intro q a x h5 h100 ho ha hcop h1 hlim
  exact GoldbachResearch.Task99.checkBalancedAll_sound (limit := 10 ^ 13) (height := 41)
    GoldbachResearch.Task99.balancedFactor_eq (by decide) GoldbachResearch.Task99.fullRangeCheck
    q a x h5 h100 ho ha hcop h1 hlim
