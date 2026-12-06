import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-- 将第 99 题的误差界限制到第 117 题的模数和求和端点范围。 -/
theorem GoldbachResearch.task117OfTask99
    (h99 : ∀ (x1 x2 x3 : ℕ), (5 : ℕ) < x1 → x1 ≤ (100 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (1 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (13 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ 1.745 * √↑x3) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3) := by
  intro q a N hq3 hq52 hOdd hNotPrime ha hCoprime hN10 hN11
  have hq5 : 5 < q := by
    by_contra! hq
    interval_cases q
    · exact hNotPrime (by decide)
    · exact (by decide : ¬ Odd (4 : ℕ)) hOdd
    · exact hNotPrime (by decide)
  have hN1 : 1 ≤ N := le_trans (by norm_num : 1 ≤ (10 : ℕ) ^ 10) hN10
  have hN13 : N ≤ 10 ^ 13 := hN11.trans (by norm_num)
  have hBound := h99 q a N hq5 (hq52.trans (by decide))
    hOdd ha hCoprime hN1 hN13
  exact hBound.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
