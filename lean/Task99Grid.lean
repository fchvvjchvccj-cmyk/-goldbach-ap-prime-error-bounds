import Task99Certificate

namespace GoldbachResearch.Task99

theorem classProduct_mono (q a : ℕ) : Monotone (classProduct q a) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [classProduct_succ]
  split
  · exact Nat.le_mul_of_pos_right _ (factor_pos _)
  · simp

private theorem classProduct_next {q a u : ℕ} (hq : 0 < q) (hm : u % q = a % q) :
    classProduct q a (u + q) = classProduct q a u * factor (u + q) := by
  have h := classProduct_succ q a (u + q - 1)
  rw [Nat.sub_add_cancel (by omega), ite_eq_left (by simpa using hm),
    classProduct_between (n := u + q - 1) hm (by omega) (by omega)] at h
  exact h

private theorem classProduct_first {q a : ℕ} (ha : a < q) (hap : 0 < a) :
    classProduct q a a = factor a := by
  have h := classProduct_succ q a (a - 1)
  rw [Nat.sub_add_cancel hap, ite_eq_left rfl, classProduct_before (n := a - 1) ha (by omega),
    one_mul] at h
  exact h

/-- 非素数幂的权重为一，可以直接复用原来的上下界。 -/
def ProductBox.update (b : ProductBox) (f : ℕ) : ProductBox := if f = 1 then b else b.mul f

theorem ProductBox.contains_update {b : ProductBox} {p f : ℕ}
    (h : b.contains p) (hf : 0 < f) : (b.update f).contains (p * f) := by
  by_cases he : f = 1
  · simpa [update, he] using h
  · simpa [update, he] using ProductBox.contains_mul h hf

/-- 从当前候选点出发，累计后续指定个数的候选点。 -/
def advanceBox (weight : ℕ → ℕ) (q : ℕ) : ℕ → ℕ → ProductBox → ProductBox
  | 0, _, b => b
  | k + 1, u, b => advanceBox weight q k (u + q) (b.update (weight (u + q)))

theorem advanceBox_contains {weight : ℕ → ℕ} (hw : ∀ n, weight n = factor n)
    {q a : ℕ} (hq : 0 < q) (k u : ℕ) (b : ProductBox)
    (hm : u % q = a % q) (hp : b.contains (classProduct q a u)) :
    (advanceBox weight q k u b).contains (classProduct q a (u + k * q)) := by
  induction k generalizing u b with
  | zero => simpa [advanceBox] using hp
  | succ k ih =>
    have hb : (b.update (weight (u + q))).contains (classProduct q a (u + q)) := by
      rw [hw, classProduct_next hq hm]
      exact ProductBox.contains_update hp (factor_pos _)
    simpa only [advanceBox, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      using ih (u + q) _ (by simpa using hm) hb

/-- 窗口目标宽度取 φ(q)√u/2，靠近起点时另限为 u/8，每次至少前进一个候选点。 -/
def gridStride (q d u : ℕ) : ℕ := max 1 (min (u / 8) (d * u.sqrt / 2) / q)

/-- 每个窗口只检查一次两端的乘积；右端裁到给定上限。 -/
def checkGrid (weight : ℕ → ℕ) (q d limit : ℕ) : ℕ → ℕ → ProductBox → Bool
  | 0, _, _ => true
  | fuel + 1, u, left =>
    if limit < u then true else
    let extra := min (gridStride q d u - 1) ((limit - u) / q)
    let last := u + extra * q
    let right := advanceBox weight q extra u left
    let next := last + q
    left.windowOK right d u (min limit (next - 1)) &&
      (if limit < next then true else
        checkGrid weight q d limit fuel next (right.update (weight next)))

theorem checkGrid_sound {weight : ℕ → ℕ} (hw : ∀ n, weight n = factor n)
    {q a limit : ℕ} (hq : 0 < q) (fuel u : ℕ) (left : ProductBox)
    (hm : u % q = a % q) (hp : left.contains (classProduct q a u))
    (hc : checkGrid weight q q.totient limit fuel u left = true) {n : ℕ}
    (hstart : u ≤ n) (hlimit : n ≤ limit) (hfuel : n < u + fuel * q) : boundAt q a n := by
  induction fuel generalizing u left with
  | zero => simp at hfuel; omega
  | succ fuel ih =>
    let extra := min (gridStride q q.totient u - 1) ((limit - u) / q)
    let last := u + extra * q
    let right := advanceBox weight q extra u left
    have hlast : u ≤ last := Nat.le_add_right _ _
    have hmLast : last % q = a % q := by simpa [last] using hm
    have hpLast : right.contains (classProduct q a last) := advanceBox_contains hw hq _ _ _ hm hp
    rw [checkGrid, ite_eq_right (show ¬ limit < u by omega)] at hc
    obtain ⟨hseg, hrest⟩ := Bool.and_eq_true_iff.mp hc
    change left.windowOK right q.totient u (min limit (last + q - 1)) = true at hseg
    change (if limit < last + q then true else checkGrid weight q q.totient limit fuel
      (last + q) (right.update (weight (last + q)))) = true at hrest
    by_cases hn : n < last + q
    · have hupper : classProduct q a n ≤ classProduct q a last := by
        by_cases hl : n ≤ last
        · exact classProduct_mono q a hl
        · exact (classProduct_between hmLast (by omega) hn).le
      unfold boundAt
      rw [← log_classProduct]
      exact ProductBox.bound_between hp hpLast (classProduct_mono q a hstart) hupper
        (Nat.totient_pos.mpr hq) hstart (le_min hlimit (by omega)) hseg
    · rw [ite_eq_right (by omega)] at hrest
      have hpNext : (right.update (weight (last + q))).contains (classProduct q a (last + q)) := by
        rw [hw, classProduct_next hq hmLast]
        exact ProductBox.contains_update hpLast (factor_pos _)
      rw [Nat.succ_mul] at hfuel
      exact ih (last + q) _ (by simpa using hmLast) hpNext hrest (by omega) (by omega)

def checkGridClass (weight : ℕ → ℕ) (q a limit : ℕ) : Bool :=
  let d := q.totient
  ProductBox.one.segmentOK d 1 (min limit (a - 1)) &&
    checkGrid weight q d limit (limit / q + 1) a (ProductBox.one.update (weight a))

theorem checkGridClass_sound {weight : ℕ → ℕ} (hw : ∀ n, weight n = factor n)
    {q a limit n : ℕ} (ha : a < q) (hap : 0 < a) (hn : 1 ≤ n) (hlimit : n ≤ limit)
    (hc : checkGridClass weight q a limit = true) : boundAt q a n := by
  have hq : 0 < q := by omega
  simp only [checkGridClass, Bool.and_eq_true] at hc
  obtain ⟨hfirst, hrest⟩ := hc
  by_cases he : n < a
  · unfold boundAt
    rw [← log_classProduct, classProduct_before ha he]
    exact ProductBox.bound_inside ProductBox.one_contains (Nat.totient_pos.mpr hq)
      hn (le_min hlimit (by omega)) hfirst
  · have hinit : (ProductBox.one.update (weight a)).contains (classProduct q a a) := by
      rw [hw, classProduct_first ha hap]
      simpa using ProductBox.contains_update ProductBox.one_contains (factor_pos a)
    apply checkGrid_sound hw hq (limit / q + 1) a _ rfl hinit hrest (by omega) hlimit
    have hlast := Nat.lt_div_mul_add (a := limit) hq
    rw [Nat.add_mul, Nat.one_mul]
    omega

def checkGridModulus (weight : ℕ → ℕ) (limit q : ℕ) : Bool :=
  (List.range q).all fun a => if a.Coprime q then checkGridClass weight q a limit else true

theorem checkGridModulus_sound {weight : ℕ → ℕ} (hw : ∀ n, weight n = factor n)
    {limit q a n : ℕ} (hq : 1 < q) (hc : checkGridModulus weight limit q = true)
    (ha : a < q) (hcop : a.Coprime q) (hn : 1 ≤ n) (hlimit : n ≤ limit) : boundAt q a n := by
  have hclass := List.all_eq_true.mp hc a (List.mem_range.mpr ha)
  rw [ite_eq_left hcop] at hclass
  have hap : 0 < a := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hcop
    omega
  exact checkGridClass_sound hw ha hap hn hlimit hclass

end GoldbachResearch.Task99
