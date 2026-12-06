import Task99Grid

namespace GoldbachResearch.Task99

/-- 分开归约八组剩余类，限制内核一次验证所需的内存。 -/
private def checkGroup (limit q g : ℕ) : Bool :=
  (List.range q).all fun a =>
    if a % 8 = g ∧ a.Coprime q then checkGridClass factor q a limit else true

set_option maxHeartbeats 12000000 in
private theorem groupChecks (q g : ℕ) (h5 : 5 < q) (h100 : q ≤ 100)
    (ho : Odd q) (hg : g < 8) : checkGroup 8192 q g = true := by
  obtain ⟨k, rfl⟩ := ho
  have hlo : 3 ≤ k := by omega
  have hhi : k ≤ 49 := by omega
  interval_cases k <;> (as_aux_lemma => interval_cases g <;> as_aux_lemma => decide +kernel)

/-- 冻结题中的全部模数和既约剩余类，在这个闭区间内都通过了内核检验。 -/
theorem verifiedGridPrefix (q a n : ℕ) (h5 : 5 < q) (h100 : q ≤ 100) (ho : Odd q)
    (ha : a < q) (hcop : a.Coprime q) (hn : 1 ≤ n) (hlimit : n ≤ 8192) : boundAt q a n := by
  have hc := groupChecks q (a % 8) h5 h100 ho (Nat.mod_lt _ (by decide))
  have hclass := List.all_eq_true.mp hc a (List.mem_range.mpr ha)
  rw [ite_eq_left (And.intro rfl hcop)] at hclass
  have hap : 0 < a := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hcop
    omega
  exact checkGridClass_sound (fun _ => rfl) ha hap hn hlimit hclass

end GoldbachResearch.Task99
