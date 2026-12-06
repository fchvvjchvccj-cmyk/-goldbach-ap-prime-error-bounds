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

/-- 从本剩余类的一个候选点走到下一个，区间右端取下个候选点的前一整数。 -/
def checkBlocks (q d limit : ℕ) : ℕ → ℕ → ProductBox → Bool
  | 0, _, _ => true
  | fuel + 1, u, b =>
    if limit < u then true else
    let next := u + q
    let r := min limit (next - 1)
    let after := b.mul (factor u)
    after.segmentOK d u r && checkBlocks q d limit fuel next after

theorem checkBlocks_sound {q a limit : ℕ} (hq : 0 < q) (fuel u : ℕ) (b : ProductBox)
    (hu : 0 < u) (hm : u % q = a % q) (hp : b.contains (classProduct q a (u - 1)))
    (hc : checkBlocks q q.totient limit fuel u b = true) {n : ℕ}
    (hstart : u ≤ n) (hlimit : n ≤ limit) (hfuel : n < u + fuel * q) : boundAt q a n := by
  induction fuel generalizing u b with
  | zero => simp at hfuel; omega
  | succ fuel ih =>
    rw [checkBlocks, ite_eq_right (by omega)] at hc
    obtain ⟨hseg, hnext⟩ := Bool.and_eq_true_iff.mp hc
    have hprod : (b.mul (factor u)).contains (classProduct q a u) := by
      have h := ProductBox.contains_mul hp (factor_pos u)
      have heq : classProduct q a u = classProduct q a (u - 1) * factor u := by
        calc
          classProduct q a u = classProduct q a (u - 1 + 1) := by congr 1; omega
          _ = _ := by rw [classProduct_succ, Nat.sub_add_cancel hu, ite_eq_left hm]
      rwa [heq]
    by_cases hn : n < u + q
    · have hle : n ≤ min limit (u + q - 1) := le_min hlimit (by omega)
      unfold boundAt
      rw [← log_classProduct, classProduct_between hm hstart hn]
      exact ProductBox.bound_inside hprod (Nat.totient_pos.mpr hq) hstart hle hseg
    · have hprior : classProduct q a (u + q - 1) = classProduct q a u :=
        classProduct_between hm (by omega) (by omega)
      apply ih (u + q) (b.mul (factor u)) (by omega) (by simpa using hm) (hprior ▸ hprod)
        hnext (by omega)
      simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfuel

def checkClass (q a limit : ℕ) : Bool :=
  let d := q.totient
  ProductBox.one.segmentOK d 1 (min limit (a - 1)) &&
    checkBlocks q d limit (limit / q + 1) a ProductBox.one

theorem checkClass_sound {q a limit n : ℕ} (ha : a < q) (hap : 0 < a)
    (hn : 1 ≤ n) (hlimit : n ≤ limit) (hc : checkClass q a limit = true) : boundAt q a n := by
  have hq : 0 < q := by omega
  simp only [checkClass, Bool.and_eq_true] at hc
  obtain ⟨hfirst, hrest⟩ := hc
  by_cases he : n < a
  · unfold boundAt
    rw [← log_classProduct, classProduct_before ha he]
    exact ProductBox.bound_inside ProductBox.one_contains (Nat.totient_pos.mpr hq)
      hn (le_min hlimit (by omega)) hfirst
  · have hinit : ProductBox.one.contains (classProduct q a (a - 1)) := by
      rw [classProduct_before ha (by omega)]
      exact ProductBox.one_contains
    apply checkBlocks_sound hq (limit / q + 1) a ProductBox.one hap rfl hinit hrest
      (by omega) hlimit
    have hlast := Nat.lt_div_mul_add (a := limit) hq
    rw [Nat.add_mul, Nat.one_mul]
    omega

def checkModulus (limit q : ℕ) : Bool :=
  (List.range q).all fun a => if a.Coprime q then checkClass q a limit else true

def checkAll (limit : ℕ) : Bool :=
  (List.range 101).all fun q => if 5 < q ∧ Odd q then checkModulus limit q else true

theorem checkModulus_sound {limit q a n : ℕ} (hq : 1 < q) (hc : checkModulus limit q = true)
    (ha : a < q) (hcop : a.Coprime q) (hn : 1 ≤ n) (hlimit : n ≤ limit) : boundAt q a n := by
  have hclass := List.all_eq_true.mp hc a (List.mem_range.mpr ha)
  rw [ite_eq_left hcop] at hclass
  have hap : 0 < a := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hcop
    omega
  exact checkClass_sound ha hap hn hlimit hclass

theorem checkAll_sound {limit : ℕ} (hc : checkAll limit = true) (q a n : ℕ)
    (h5 : 5 < q) (h100 : q ≤ 100) (ho : Odd q) (ha : a < q) (hcop : a.Coprime q)
    (hn : 1 ≤ n) (hlimit : n ≤ limit) : boundAt q a n := by
  have hq := List.all_eq_true.mp hc q (List.mem_range.mpr (by omega))
  rw [ite_eq_left (And.intro h5 ho)] at hq
  exact checkModulus_sound (by omega) hq ha hcop hn hlimit

set_option maxHeartbeats 1600000 in
private theorem prefixChecks (q : ℕ) (h5 : 5 < q) (h100 : q ≤ 100) (ho : Odd q) :
    checkModulus 1024 q = true := by
  obtain ⟨k, rfl⟩ := ho
  have hlo : 3 ≤ k := by omega
  have hhi : k ≤ 49 := by omega
  interval_cases k <;> as_aux_lemma => decide +kernel

/-- 对冻结题中的全部模数与既约剩余类，内核已直接检查这个初始区间。 -/
theorem verifiedPrefix (q a n : ℕ) (h5 : 5 < q) (h100 : q ≤ 100) (ho : Odd q)
    (ha : a < q) (hcop : a.Coprime q) (hn : 1 ≤ n) (hlimit : n ≤ 1024) :
    |(∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) -
      (n : ℝ) / (q.totient : ℝ)| ≤ 1.745 * Real.sqrt (n : ℝ) :=
  checkModulus_sound (by omega) (prefixChecks q h5 h100 ho) ha hcop hn hlimit


end GoldbachResearch.Task99
