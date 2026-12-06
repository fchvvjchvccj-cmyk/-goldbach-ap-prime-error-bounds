import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

theorem GoldbachResearch.firstOfTask99
    (h99 : ∀ (x1 x2 x3 : ℕ), (5 : ℕ) < x1 → x1 ≤ (100 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (1 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (13 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ 1.745 * √↑x3) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → (10 : ℕ) ^ (11 : ℕ) < x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x13 ∈ Finset.range (x3 + (1 : ℕ)) with x13 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x13 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3) := by
  intro q a N hq3 hq52 hOdd hNotPrime ha hCoprime _ hN11 hN12
  have hq5 : 5 < q := by
    by_contra! hq
    interval_cases q
    · exact hNotPrime (by decide)
    · exact (by decide : ¬ Odd (4 : ℕ)) hOdd
    · exact hNotPrime (by decide)
  have hNPos : 1 ≤ N := (Nat.zero_le _).trans_lt hN11
  have hBound := h99 q a N hq5
    (hq52.trans (by decide)) hOdd ha hCoprime hNPos (hN12.trans (by norm_num))
  exact hBound.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
