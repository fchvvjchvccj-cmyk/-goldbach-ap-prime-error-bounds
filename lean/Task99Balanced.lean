import Task99Grid

namespace GoldbachResearch.Task99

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

end GoldbachResearch.Task99
