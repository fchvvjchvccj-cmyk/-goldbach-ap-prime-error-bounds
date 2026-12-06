import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Conjectures.Cuts.Taske136ca2f49e6ecaaeabefe9c

theorem Conjectures.Cuts.Taska524b481c147274b52d61807 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3) := by
  intro q a N hq3 hq52 hOdd hNotPrime ha hCoprime hN10 hN11
  have hq5 : 5 < q := by
    by_contra! hq
    interval_cases q
    · exact hNotPrime (by decide)
    · exact (by decide : ¬ Odd (4 : ℕ)) hOdd
    · exact hNotPrime (by decide)
  have hN1 : 1 ≤ N := le_trans (by norm_num : 1 ≤ (10 : ℕ) ^ 10) hN10
  have hN13 : N ≤ 10 ^ 13 := hN11.trans (by norm_num)
  have hBound := Conjectures.Cuts.Taske136ca2f49e6ecaaeabefe9c q a N hq5 (hq52.trans (by decide))
    hOdd ha hCoprime hN1 hN13
  exact hBound.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
