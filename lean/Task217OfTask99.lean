import Conjectures.Cuts.Cutfd3af527de09cf148c3333e6
import Conjectures.Cuts.Task6a9f17c7684bbd0ea37dee19

/-- 使用第 99 题的估计和已验证的补集估计，覆盖第 217 题的全部范围。 -/
theorem GoldbachResearch.task217OfTask99
    (h99 : ∀ (q a x : ℕ), 5 < q → q ≤ 100 → Odd q → a < q → a.Coprime q →
      1 ≤ x → x ≤ 10 ^ 13 →
      |(∑ n ∈ Finset.range (x + 1) with n % q = a % q, ArithmeticFunction.vonMangoldt n) -
        (x : ℝ) / q.totient| ≤ 1.745 * √(x : ℝ)) :
    ∀ (q a x : ℕ), 3 ≤ q → q ≤ 105 → Odd q → ¬Nat.Prime q → a < q → a.Coprime q →
      10 ^ 12 ≤ x →
      |(∑ n ∈ Finset.range (x + 1) with n % q = a % q, ArithmeticFunction.vonMangoldt n) -
        (x : ℝ) / q.totient| ≤ (x : ℝ) / (3360 * Real.log (x : ℝ)) :=
  Conjectures.Cuts.Cutfd3af527de09cf148c3333e6 h99 Conjectures.Cuts.Task6a9f17c7684bbd0ea37dee19
