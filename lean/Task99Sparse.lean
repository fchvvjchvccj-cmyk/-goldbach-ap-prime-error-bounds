import Task99Sieve

namespace GoldbachResearch.Task99

/-- 跳点记录素数幂的位置及其素数底数。 -/
abbrev PrimeJump := ℕ × ℕ

private def jumpAt (w : ℕ → ℕ) (k : ℕ) : Option PrimeJump :=
  let f := w k
  if f = 1 then none else some (k, f)

def primeJumps (w : ℕ → ℕ) (limit : ℕ) : List PrimeJump :=
  (List.range (limit + 1)).filterMap (jumpAt w)

private def blockJumps (base count : ℕ) : List PrimeJump :=
  if count = 0 then [] else
    let table := sieveWeights base count
    (List.range' base count).filterMap (jumpAt (weightFromBlock base table))

private theorem blockJumps_eq (base count : ℕ) :
    blockJumps base count = (List.range' base count).filterMap (jumpAt factor) := by
  by_cases hc : count = 0
  · simp [hc, blockJumps]
  · simp only [blockJumps, ite_eq_right hc, funext (weightFromBlock_eq base count)]

private def jumpChunks (width tailLength : ℕ) : ℕ → ℕ → List PrimeJump
  | 0, base => blockJumps base tailLength
  | k + 1, base => blockJumps base width ++ jumpChunks width tailLength k (base + width)

private theorem jumpChunks_eq (width tailLength k base : ℕ) :
    jumpChunks width tailLength k base =
      (List.range' base (k * width + tailLength)).filterMap (jumpAt factor) := by
  induction k generalizing base with
  | zero => simp [jumpChunks, blockJumps_eq]
  | succ k ih =>
    rw [jumpChunks, blockJumps_eq, ih, ← List.filterMap_append, List.range'_append_1, Nat.succ_mul]
    congr 2
    omega

/-- 只为一段整数分配筛表；最后一段取实际余数，拼接后跳点既不遗漏也不重复。 -/
def segmentedPrimeJumps (blockSize limit : ℕ) : List PrimeJump :=
  let width := max 1 blockSize
  jumpChunks width ((limit + 1) % width) ((limit + 1) / width) 0

theorem segmentedPrimeJumps_eq (blockSize limit : ℕ) :
    segmentedPrimeJumps blockSize limit = primeJumps factor limit := by
  unfold segmentedPrimeJumps primeJumps
  rw [jumpChunks_eq, Nat.mul_comm ((limit + 1) / _) _, Nat.div_add_mod, List.range_eq_range']

/-- 每个跳点按照模 q 的余数放进一张表，同时保留每个桶中的时间顺序。 -/
def jumpBuckets (q : ℕ) (es : List PrimeJump) : Array (List PrimeJump) :=
  es.foldr (fun e arr => arr.modify (e.1 % q) (e :: ·)) (Array.replicate q [])

private theorem lookup_jumpBuckets {q a : ℕ} (ha : a < q) (es : List PrimeJump) :
    (jumpBuckets q es)[a]? = some (es.filter (fun e => e.1 % q == a)) := by
  induction es with
  | nil => simp [jumpBuckets, ha]
  | cons e es ih =>
    change ((jumpBuckets q es).modify (e.1 % q) (e :: ·))[a]? = _
    by_cases hm : e.1 % q = a <;> simp [Array.getElem?_modify, hm, ih]

private def jumpProduct (n : ℕ) : List PrimeJump → ℕ
  | [] => 1
  | e :: es => (if e.1 ≤ n then e.2 else 1) * jumpProduct n es

private theorem jumpProduct_append (n : ℕ) (xs ys : List PrimeJump) :
    jumpProduct n (xs ++ ys) = jumpProduct n xs * jumpProduct n ys := by
  induction xs with
  | nil => simp [jumpProduct]
  | cons e es ih => simp [jumpProduct, ih, Nat.mul_assoc]

private def classJumps (w : ℕ → ℕ) (limit q a : ℕ) : List PrimeJump :=
  (primeJumps w limit).filter (fun e => e.1 % q == a)

private theorem jumpProduct_step (w : ℕ → ℕ) (limit q a n : ℕ) :
    jumpProduct n (classJumps w (limit + 1) q a) =
      jumpProduct n (classJumps w limit q a) *
        (if limit + 1 ≤ n ∧ (limit + 1) % q = a then w (limit + 1) else 1) := by
  unfold classJumps primeJumps
  rw [List.range_succ (n := limit + 1), List.filterMap_append, List.filter_append, jumpProduct_append]
  by_cases hu : w (limit + 1) = 1
  · simp [jumpAt, hu, jumpProduct]
  · by_cases hm : (limit + 1) % q = a <;> by_cases he : limit + 1 ≤ n <;>
      simp [jumpAt, hu, hm, he, jumpProduct]

private theorem jumpProduct_class {w : ℕ → ℕ} (hw : ∀ k, w k = factor k)
    (limit q a n : ℕ) (ha : a < q) :
    jumpProduct n (classJumps w limit q a) = classProduct q a (min n limit) := by
  induction limit with
  | zero => simp [classJumps, primeJumps, jumpAt, hw, factor, jumpProduct, classProduct,
      Finset.prod_filter]
  | succ limit ih =>
    rw [jumpProduct_step, ih, hw]
    by_cases he : limit + 1 ≤ n
    · rw [min_eq_right he, min_eq_right (by omega : limit ≤ n), classProduct_succ]
      simp [he, Nat.mod_eq_of_lt ha]
    · simp [he, min_eq_left (by omega : n ≤ limit), min_eq_left (by omega : n ≤ limit + 1)]

private abbrev Ordered (es : List PrimeJump) := es.Pairwise (fun e f => e.1 < f.1)
private abbrev Positive (es : List PrimeJump) := ∀ e ∈ es, 0 < e.2

private theorem jumpAt_some {w : ℕ → ℕ} {k : ℕ} {e : PrimeJump}
    (h : jumpAt w k = some e) : e = (k, w k) := by
  dsimp [jumpAt] at h
  split at h <;> simp_all

private theorem ordered_classJumps (w : ℕ → ℕ) (limit q a : ℕ) : Ordered (classJumps w limit q a) := by
  apply List.Pairwise.filter
  apply List.Pairwise.filterMap _ _ List.pairwise_lt_range
  intro i j hij e he f hf
  simpa [jumpAt_some he, jumpAt_some hf] using hij

private theorem positive_classJumps {w : ℕ → ℕ} (hw : ∀ k, w k = factor k)
    (limit q a : ℕ) : Positive (classJumps w limit q a) := by
  intro e he
  obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp (List.mem_filter.mp he).1
  simpa [jumpAt_some hk, hw] using factor_pos k

/-- 一次取完截至 cutoff 的跳点。剩余链表与新乘积一起交给下一个窗口。 -/
private def consumeJumps (cutoff : ℕ) : List PrimeJump → ProductBox → ProductBox × List PrimeJump
  | [], b => (b, [])
  | e :: es, b =>
    if e.1 ≤ cutoff then consumeJumps cutoff es (b.mul e.2) else (b, e :: es)

private theorem jumpProduct_before {n : ℕ} (es : List PrimeJump) (he : ∀ e ∈ es, n < e.1) :
    jumpProduct n es = 1 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h := he e (List.mem_cons_self ..)
    simp [jumpProduct, Nat.not_le.mpr h, ih (fun f hf => he f (List.mem_cons_of_mem _ hf))]

private theorem consumeJumps_spec (cutoff : ℕ) (es : List PrimeJump) (b : ProductBox) {p : ℕ}
    (hb : b.contains p) (ho : Ordered es) (hp : Positive es) :
    let res := consumeJumps cutoff es b
    res.1.contains (p * jumpProduct cutoff es) ∧ Ordered res.2 ∧ Positive res.2 ∧
    ∀ n, cutoff ≤ n → (p * jumpProduct cutoff es) * jumpProduct n res.2 = p * jumpProduct n es := by
  induction es generalizing b p with
  | nil => simpa [consumeJumps, jumpProduct] using hb
  | cons e es ih =>
    have hpos : 0 < e.2 := hp _ (List.mem_cons_self ..)
    have htail : Positive es := fun f hf => hp f (List.mem_cons_of_mem _ hf)
    by_cases he : e.1 ≤ cutoff
    · rw [consumeJumps, ite_eq_left he]
      obtain ⟨hb', ho', hp', hrest⟩ := ih (b.mul _) (ProductBox.contains_mul hb hpos)
        (List.pairwise_cons.mp ho).2 htail
      simp only [jumpProduct, ite_eq_left he, ← Nat.mul_assoc]
      refine ⟨hb', ho', hp', fun n hn => ?_⟩
      simpa [he.trans hn, Nat.mul_assoc] using hrest n hn
    · have first : cutoff < e.1 := by omega
      have hz := jumpProduct_before (e :: es) (by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact first
        · exact first.trans ((List.pairwise_cons.mp ho).1 _ hf))
      simp only [consumeJumps, ite_eq_right he, hz, Nat.mul_one]
      exact ⟨hb, ho, hp, fun _ _ => trivial⟩

/-- 只遍历素数幂跳点，在和稠密版相同的窗口上检查两端界。 -/
def checkSparse (q d limit : ℕ) : ℕ → ℕ → ProductBox → List PrimeJump → Bool
  | 0, _, _, _ => true
  | fuel + 1, u, b, es =>
    if limit < u then true else
    let r := min limit (u + q * gridStride q d u - 1)
    let left := consumeJumps u es b
    let right := consumeJumps r left.2 left.1
    left.1.windowOK right.1 d u r &&
      (if r = limit then true else checkSparse q d limit fuel (r + 1) right.1 right.2)

private theorem checkSparse_sound {q a limit n : ℕ} (hq : 0 < q) (fuel u : ℕ)
    (b : ProductBox) (es : List PrimeJump) {p : ℕ} (hb : b.contains p)
    (ho : Ordered es) (hp : Positive es)
    (hval : ∀ x, u ≤ x → x ≤ limit → p * jumpProduct x es = classProduct q a x)
    (hc : checkSparse q q.totient limit fuel u b es = true)
    (hu : u ≤ n) (hn : n ≤ limit) (hf : n < u + fuel) : boundAt q a n := by
  induction fuel generalizing u b es p with
  | zero => omega
  | succ fuel ih =>
    let r := min limit (u + q * gridStride q q.totient u - 1)
    let left := consumeJumps u es b
    let right := consumeJumps r left.2 left.1
    have hw : 0 < q * gridStride q q.totient u := Nat.mul_pos hq (by unfold gridStride; omega)
    have hur : u ≤ r := le_min (by omega) (by omega)
    have hrl : r ≤ limit := min_le_left ..
    rw [checkSparse, ite_eq_right (by omega)] at hc
    obtain ⟨hwin, hmore⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hbL, hoL, hpL, hL⟩ := consumeJumps_spec u es b hb ho hp
    obtain ⟨hbR, hoR, hpR, hR⟩ := consumeJumps_spec r left.2 left.1 hbL hoL hpL
    have leftEq := hval u le_rfl (by omega)
    have rightEq := (hL r hur).trans (hval r hur hrl)
    by_cases he : n ≤ r
    · unfold boundAt
      rw [← log_classProduct]
      exact ProductBox.bound_between (leftEq ▸ hbL) (rightEq ▸ hbR)
        (classProduct_mono q a hu) (classProduct_mono q a he) (Nat.totient_pos.mpr hq) hu he hwin
    · change (if r = limit then true else
        checkSparse q q.totient limit fuel (r + 1) right.1 right.2) = true at hmore
      rw [ite_eq_right (by omega)] at hmore
      apply ih (r + 1) right.1 right.2 hbR hoR hpR _ hmore (by omega) (by omega)
      intro x hx hl
      exact (hR x (by omega)).trans ((hL x (by omega)).trans (hval x (by omega) hl))

def checkSparseModulus (es : List PrimeJump) (limit q : ℕ) : Bool :=
  let buckets := jumpBuckets q es
  (List.range q).all fun a => if a.Coprime q then
    ProductBox.one.segmentOK q.totient 1 (min limit (a - 1)) &&
      checkSparse q q.totient limit (limit + 1) a ProductBox.one ((buckets[a]?).getD [])
    else true

theorem checkSparseModulus_sound {w : ℕ → ℕ} (hw : ∀ k, w k = factor k) {q a n limit : ℕ}
    (hq : 1 < q) (ha : a < q) (hcop : a.Coprime q) (hn : 1 ≤ n) (hl : n ≤ limit)
    (hc : checkSparseModulus (primeJumps w limit) limit q = true) : boundAt q a n := by
  have hclass := List.all_eq_true.mp hc a (List.mem_range.mpr ha)
  rw [ite_eq_left hcop, lookup_jumpBuckets ha] at hclass
  obtain ⟨hfirst, hrest⟩ := Bool.and_eq_true_iff.mp hclass
  by_cases he : n < a
  · unfold boundAt
    rw [← log_classProduct, classProduct_before ha he]
    exact ProductBox.bound_inside ProductBox.one_contains (Nat.totient_pos.mpr (by omega))
      hn (le_min hl (by omega)) hfirst
  · apply checkSparse_sound (by omega) (limit + 1) a ProductBox.one (classJumps w limit q a)
      ProductBox.one_contains (ordered_classJumps w limit q a) (positive_classJumps hw limit q a) _
      hrest (by omega) hl (by omega)
    intro x _ hx
    simpa [min_eq_left hx] using jumpProduct_class hw limit q a x ha

/-- 筛出素数幂一次，再按各模数分发给全部既约剩余类。 -/
def checkSievedPrefix (limit : ℕ) (blockSize : ℕ := 65536) : Bool :=
  let es := segmentedPrimeJumps blockSize limit
  (List.range 101).all fun q => if 5 < q ∧ Odd q then checkSparseModulus es limit q else true

theorem checkSievedPrefix_sound {limit blockSize : ℕ} (hc : checkSievedPrefix limit blockSize = true)
    (q a n : ℕ) (h5 : 5 < q) (h100 : q ≤ 100) (ho : Odd q) (ha : a < q)
    (hcop : a.Coprime q) (hn : 1 ≤ n) (hl : n ≤ limit) : boundAt q a n := by
  have hmod := List.all_eq_true.mp hc q (List.mem_range.mpr (by omega))
  rw [ite_eq_left ⟨h5, ho⟩, segmentedPrimeJumps_eq] at hmod
  exact checkSparseModulus_sound (fun _ => rfl) (by omega) ha hcop hn hl hmod

end GoldbachResearch.Task99
