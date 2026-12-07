import Task99CountCore
import Task99Sieve

namespace GoldbachResearch.Task99
namespace Count

def Mass.covers (b : Mass) (x : ℝ) : Prop := (b.lo : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ)

private theorem covers_add {b c : Mass} {x y : ℝ} (hb : b.covers x) (hc : c.covers y) :
    (b.add c).covers (x + y) := by
  simpa [Mass.add, Mass.covers] using And.intro (add_le_add hb.1 hc.1) (add_le_add hb.2 hc.2)

private theorem squareBox_sound {b : ProductBox} {x : ℕ} (hb : b.contains x) :
    (squareBox b).contains (x * x) := by
  obtain ⟨hb, h₁, h₂⟩ := hb
  let s := (b.lower * b.lower).log2 - 96
  have hpow : 2 ^ s ≤ b.lower * b.lower :=
    (Nat.le_log2 (Nat.mul_pos hb hb).ne').mp (Nat.sub_le _ _)
  have hpos : 0 < 2 ^ s := by positivity
  have hl := Nat.mul_le_mul h₁ h₁
  have hu := Nat.mul_le_mul h₂ h₂
  rw [Nat.mul_mul_mul_comm, ← pow_add] at hl hu
  change 0 < _ / 2 ^ s ∧ _ / 2 ^ s * 2 ^ (_ + s) ≤ _ ∧
    _ ≤ (b.upper * b.upper + (2 ^ s - 1)) / 2 ^ s * 2 ^ (_ + s)
  refine ⟨Nat.div_pos hpow hpos, ?_, ?_⟩
  · rw [pow_add, ← Nat.mul_assoc, Nat.mul_right_comm]
    exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans hl
  · rw [pow_add, ← Nat.mul_assoc, Nat.mul_right_comm]
    apply hu.trans
    apply Nat.mul_le_mul_right
    have h := Nat.lt_div_mul_add (a := b.upper * b.upper + (2 ^ s - 1)) hpos
    omega

private theorem amplified_sound {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (amplified n k).contains (n ^ (2 ^ k)) := by
  induction k with
  | zero => simpa [amplified, ProductBox.contains] using hn
  | succ k ih => simpa [amplified, pow_succ (2 : ℕ), Nat.mul_two, pow_add] using squareBox_sound ih

theorem logMass_sound {n : ℕ} (hn : 0 < n) :
    (logMass n).covers (10000000000 * Real.log (n : ℝ)) := by
  by_cases hs : n ≤ 1
  · have : n = 1 := by omega
    simp [this, logMass, Mass.covers]
  rw [logMass, ite_eq_right hs]
  let b := amplified n 32
  have hb := ProductBox.log_bounds (amplified_sound hn 32)
  change (b.logLower : ℝ) ≤ 10000000000 * Real.log ((n ^ (2 ^ 32) : ℕ) : ℝ) ∧
    10000000000 * Real.log ((n ^ (2 ^ 32) : ℕ) : ℝ) ≤ (b.logUpper : ℝ) at hb
  rw [Nat.cast_pow, Real.log_pow] at hb
  have hl : ((b.logLower / 2 ^ 32 : ℕ) : ℝ) * (2 ^ 32 : ℝ) ≤ (b.logLower : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self b.logLower (2^32)
  have hu : (b.logUpper : ℝ) < ((b.logUpper / 2 ^ 32 : ℕ) : ℝ) * (2 ^ 32 : ℝ) + 2 ^ 32 := by
    exact_mod_cast Nat.lt_div_mul_add (a := b.logUpper) (by decide : 0 < 2 ^ 32)
  change ((b.logLower / 2 ^ 32 : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((b.logUpper / 2 ^ 32 + 1 : ℕ) : ℝ)
  push_cast at hb ⊢
  constructor <;> linarith only [hb.1, hb.2, hl, hu]

private theorem record_sound {b : Bin} {x : ℝ} {l n r f : ℕ}
    (hl : 0 < l) (hln : l ≤ n) (hnr : n ≤ r) (hf : 0 < f)
    (hb : (b.mass (logMass l) (logMass r)).covers x) :
    ((b.record n f).mass (logMass l) (logMass r)).covers
      (x + 10000000000 * Real.log (f : ℝ)) := by
  by_cases he : f = n
  · subst f
    have hlo := (logMass_sound hl).1.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (x := (l : ℝ)) (y := (n : ℝ)) (by exact_mod_cast hl)
        (by exact_mod_cast hln)) (by positivity))
    have hhi := (mul_le_mul_of_nonneg_left
      (Real.log_le_log (x := (n : ℝ)) (y := (r : ℝ)) (by exact_mod_cast hf)
        (by exact_mod_cast hnr)) (by positivity)).trans
      (logMass_sound (hl.trans_le (hln.trans hnr))).2
    simpa [Bin.record, Bin.mass, Mass.covers, Nat.add_mul, Nat.cast_add, add_assoc, add_left_comm,
      add_comm] using And.intro (add_le_add hb.1 hlo) (add_le_add hb.2 hhi)
  · have h := logMass_sound hf
    simpa [Bin.record, he, Bin.mass, Mass.covers, Mass.add, Nat.cast_add, add_assoc] using
      And.intro (add_le_add hb.1 h.1) (add_le_add hb.2 h.2)

private noncomputable def psi (q a n : ℕ) : ℝ := 10000000000 * Real.log (classProduct q a n : ℝ)

private theorem class_pos (q a n : ℕ) : 0 < classProduct q a n := by
  apply Finset.prod_pos
  exact fun k _ => factor_pos k

private theorem psi_step {q a : ℕ} (ha : a < q) (n : ℕ) :
    psi q a (n + 1) = psi q a n +
      (if (n + 1) % q = a then 10000000000 * Real.log (factor (n+1) : ℝ) else 0) := by
  rw [psi, psi, classProduct_succ, Nat.mod_eq_of_lt ha]
  split
  · rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (class_pos q a n).ne')
      (by exact_mod_cast (factor_pos (n+1)).ne'), mul_add]
  · simp

private theorem collect_sound {w : ℕ → ℕ} (hw : ∀ n, w n = factor n)
    {q a l r : ℕ} (ha : a < q) (hl : 0 < l) (k u : ℕ) (bins : Array Bin)
    (hu : l ≤ u) (hr : u + k ≤ r)
    (hb : ∃ b, bins[a]? = some b ∧
      (b.mass (logMass l) (logMass r)).covers (psi q a u - psi q a l)) :
    ∃ b, (collect w q k u bins)[a]? = some b ∧
      (b.mass (logMass l) (logMass r)).covers (psi q a (u+k) - psi q a l) := by
  induction k generalizing u bins with
  | zero => simpa [collect] using hb
  | succ k ih =>
    rw [collect, show u + (k+1) = (u+1)+k by omega]
    apply ih _ _ (by omega) (by omega)
    obtain ⟨b, hget, hmass⟩ := hb
    rw [hw, psi_step ha]
    by_cases hf : factor (u+1) = 1
    · exact ⟨b, by simp [recordAt, hf, hget], by simpa [hf] using hmass⟩
    · by_cases he : (u+1) % q = a
      · refine ⟨b.record (u+1) (factor (u+1)), by simp [recordAt, hf, he, Array.getElem?_modify, hget], ?_⟩
        simpa only [ite_eq_left he, add_sub_right_comm] using
          record_sound hl (by omega : l ≤ u+1) (by omega : u+1 ≤ r) (factor_pos _) hmass
      · exact ⟨b, by simp [recordAt, hf, he, Array.getElem?_modify, hget], by simpa [he] using hmass⟩

private def directBins (q l width : ℕ) : Array Bin :=
  collect factor q width l (Array.replicate q {})

private theorem consume_after (w : ℕ → ℕ) (q stop : ℕ) (xs : List ℕ) (bins : Array Bin)
    (h : ∀ n ∈ xs, stop < n) :
    consume q stop (xs.foldr (pushHit w) []) bins = bins := by
  induction xs with
  | nil => rfl
  | cons n ns ih =>
    have hn := h n (by simp)
    have ht := ih (fun k hk => h k (by simp [hk]))
    by_cases hf : w n = 1 <;> simp [pushHit, consume, hf, hn, ht]

private theorem consume_range (w : ℕ → ℕ) (q width extra l : ℕ) (bins : Array Bin) :
    consume q (l+width) ((List.range' (l+1) (width+extra)).foldr (pushHit w) []) bins =
      collect w q width l bins := by
  induction width generalizing l bins with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_add, collect]
    apply consume_after
    intro n hn
    have hh := List.mem_range'.mp hn
    obtain ⟨i, _, hi⟩ := hh
    omega
  | succ width ih =>
    simp only [Nat.succ_add, List.range'_succ, List.foldr_cons, collect]
    have he : l+(width+1) = (l+1)+width := by omega
    by_cases hf : w (l+1) = 1
    · simpa [he, pushHit, hf, recordAt] using ih (l+1) bins
    · simp [pushHit, hf, consume, he, ih, show ¬ l+1+width ≤ l by omega]

private theorem gatherHits_eq (w : ℕ → ℕ) (start size : ℕ) (tail : List Hit) :
    gatherHits w start size tail = (List.range' start size).foldr (pushHit w) tail := by
  induction size generalizing tail with
  | zero => rfl
  | succ k ih =>
    rw [gatherHits, ih, ← List.range'_append_1 (s := start) (m := k) (n := 1), List.foldr_append]
    rfl

private theorem fold_pages (w : ℕ → ℕ) (base size pages start : ℕ)
    (h : size ≤ (start+pages)*64) :
    ((List.range' start pages).foldr (pageHits w base size) []) =
      (List.range' (base+1+start*64) (size-start*64)).foldr (pushHit w) [] := by
  induction pages generalizing start with
  | zero =>
    have he : size-start*64 = 0 := by omega
    simp [he]
  | succ pages ih =>
    rw [List.range'_succ, List.foldr_cons, ih (start+1) (by omega)]
    unfold pageHits
    rw [gatherHits_eq]
    rw [← List.foldr_append]
    by_cases hs : (start+1)*64 ≤ size
    · rw [min_eq_left (by omega)]
      have hs' : base+1+(start+1)*64 = base+1+start*64+64 := by omega
      rw [hs', List.range'_append_1, show 64 + (size-(start+1)*64) = size-start*64 by omega]
    · rw [min_eq_right (by omega), show size-(start+1)*64 = 0 by omega]
      simp

private theorem drop_before (w : ℕ → ℕ) (l : ℕ) (xs : List ℕ) (h : ∀ n ∈ xs, l < n) :
    ((xs.foldr (pushHit w) []).dropWhile (fun e => e.1 ≤ l)) = xs.foldr (pushHit w) [] := by
  induction xs with
  | nil => rfl
  | cons n ns ih =>
    have ht := ih (fun k hk => h k (by simp [hk]))
    have hn := h n (by simp)
    by_cases hf : w n = 1 <;> simp [pushHit, hf, ht, Nat.not_le.mpr hn]

private theorem skip_hits (w : ℕ → ℕ) (l skip rest : ℕ) :
    (((List.range' (l+1) (skip+rest)).foldr (pushHit w) []).dropWhile
      (fun e => e.1 ≤ l+skip)) = (List.range' (l+skip+1) rest).foldr (pushHit w) [] := by
  induction skip generalizing l with
  | zero =>
    simp only [Nat.zero_add, Nat.add_zero]
    apply drop_before
    intro n hn
    obtain ⟨i, _, hi⟩ := List.mem_range'.mp hn
    omega
  | succ k ih =>
    rw [Nat.succ_add, List.range'_succ, List.foldr_cons]
    have he : l+(k+1) = (l+1)+k := by omega
    by_cases hf : w (l+1) = 1 <;> simpa [pushHit, hf, he] using ih (l+1)

/-- 只核验少量跳点时，改用逐点权重，省去整段筛表的内核展开。 -/
theorem makeIndex_eq_pointwise (base size : ℕ) :
    makeIndex base size = indexByWeight directWeight base size := by
  have h := funext (blockWeight_eq (base+1) size)
  rw [show base+1+size-1 = base+size by omega] at h
  rw [makeIndex, h, funext directWeight_eq]

private theorem fromIndex_eq (base size : ℕ) :
    fromIndex base size (makeIndex base size) = directBins := by
  funext q l width
  unfold fromIndex
  split
  · rename_i hb
    let i := (l-base)/64
    let skip := (l-base)%64
    have hi : (l-base)/64 < size/64+1+1 := by omega
    have hs : base+i*64+skip = l := by dsimp [i, skip]; omega
    simp only [lookup, makeIndex_eq_pointwise, indexByWeight, funext directWeight_eq,
      List.getElem?_toArray, List.getElem?_scanr,
      List.length_range', hi, ↓reduceIte, Option.getD_some, List.drop_range', Nat.mul_one,
      Nat.zero_add]
    change consume q _ ((((List.range' i (size/64+1-i)).foldr _ []).dropWhile _)) _ = _
    rw [fold_pages _ _ _ _ _ (by dsimp [i]; omega)]
    rw [show base+1+i*64 = base+i*64+1 by omega,
      show size-i*64 = skip+(width+(base+size-(l+width))) by omega, ← hs]
    rw [skip_hits, hs]
    exact consume_range factor q width _ l _
  · simp [directBins, funext directWeight_eq]

private def Prefix (q u : ℕ) (totals : Array Mass) : Prop :=
  ∀ a < q, a.Coprime q → (lookup totals a).covers (psi q a u)

private theorem advance_sound {w : BinSource} (hw : w = directBins)
    {q l : ℕ} {old : Array Mass} (hl : 0 < l) (hp : Prefix q l old) (width : ℕ) :
    Prefix q (l+width) (advance w q l width old) := by
  intro a ha hcop
  subst w
  have h := collect_sound (w := factor) (fun _ => rfl) ha hl width l (Array.replicate q {}) le_rfl le_rfl
  obtain ⟨b, hget, hb⟩ := h ⟨{}, by simp [ha], by simp [Bin.mass, Mass.covers]⟩
  simpa [lookup, advance, directBins, Array.getElem?_ofFn, ha, hget] using
    (show ((lookup old a).add (b.mass (logMass l) (logMass (l+width)))).covers
      (psi q a (l+width)) by simpa using covers_add (hp a ha hcop) hb)

private def CoversSpan (q l r : ℕ) : Prop :=
  ∀ a n, a < q → a.Coprime q → l < n → n ≤ r → boundAt q a n

private theorem passes_sound {q l r : ℕ} {old next : Array Mass} (hq : 0 < q)
    (hp : Prefix q l old) (hn : Prefix q r next) (hc : passes q q.totient l r old next = true) :
    CoversSpan q l r := by
  intro a n ha hcop hl hr
  have h := List.all_eq_true.mp hc a (List.mem_range.mpr ha)
  change (if a.Coprime q then massWindowOK (lookup old a).lo (lookup next a).hi
    q.totient l r else true) = true at h
  rw [ite_eq_left hcop] at h
  have mono {x y : ℕ} (hxy : x ≤ y) : psi q a x ≤ psi q a y :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast class_pos q a x)
      (by exact_mod_cast classProduct_mono q a hxy)) (by positivity)
  unfold boundAt
  rw [← log_classProduct]
  exact massWindow_sound (Real.log_nonneg (by exact_mod_cast class_pos q a n))
    ((hp a ha hcop).1.trans (mono hl.le)) ((mono hr).trans (hn a ha hcop).2)
    (Nat.totient_pos.mpr hq) hl.le hr h

private theorem tryWidth_sound {w : BinSource} (hw : w = directBins)
    {q l : ℕ} {old : Array Mass} (hq : 0 < q) (hl : 0 < l) (hp : Prefix q l old)
    {step : ℕ} {next : Array Mass} (fuel width : ℕ)
    (h : tryWidth w q q.totient l old fuel width = some (step,next)) :
    0 < step ∧ step ≤ width ∧ Prefix q (l+step) next ∧ CoversSpan q l (l+step) := by
  induction fuel generalizing width with
  | zero => simp [tryWidth] at h
  | succ fuel ih =>
    simp only [tryWidth] at h
    split at h
    · contradiction
    · split at h
      · rename_i ok
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        have hn := advance_sound hw hl hp width
        exact ⟨by omega, le_rfl, hn, passes_sound hq hp hn ok⟩
      · split at h
        · contradiction
        · obtain ⟨hs, hb, hn, hc⟩ := ih _ h
          exact ⟨hs, hb.trans (Nat.div_le_self _ _), hn, hc⟩

private theorem sweep_sound {w : BinSource} (hw : w = directBins) {q stop : ℕ} (hq : 0 < q)
    (fuel l : ℕ) (old next : Array Mass) (hl : 0 < l) (hle : l ≤ stop)
    (hp : Prefix q l old) (h : sweep w q q.totient stop fuel l old = some next) :
    Prefix q stop next ∧ CoversSpan q l stop := by
  induction fuel generalizing l old with
  | zero =>
    simp only [sweep] at h
    split at h
    · rename_i he
      cases h
      exact ⟨he ▸ hp, fun _ _ _ _ h₁ h₂ => by omega⟩
    · contradiction
  | succ fuel ih =>
    simp only [sweep] at h
    split at h
    · rename_i he
      cases h
      exact ⟨he ▸ hp, fun _ _ _ _ h₁ h₂ => by omega⟩
    · split at h
      · contradiction
      · rename_i step ns widthOk
        obtain ⟨hs, hmax, hn, first⟩ := tryWidth_sound hw hq hl hp _ _ widthOk
        have hnext : l+step ≤ stop := by omega
        obtain ⟨out, rest⟩ := ih (l+step) ns (by omega) hnext hn h
        refine ⟨out, fun a n ha hc hn₁ hn₂ => ?_⟩
        by_cases hh : n ≤ l+step
        · exact first a n ha hc hn₁ hh
        · exact rest a n ha hc (by omega) hn₂

private def AllPrefixes (l : ℕ) (old : Totals) : Prop :=
  ∀ i < 47, Prefix (modulus i) l (lookup old i)

private theorem countTotient_eq (q : ℕ) : countTotient q = q.totient := by
  rw [countTotient, Nat.totient, Finset.card, Finset.filter_val, Finset.range_val,
    ← Multiset.countP_eq_card_filter, ← Multiset.coe_range]
  rfl

private theorem nativeBins_eq_kernel (l width : ℕ) :
    fromIndex l width (makeIndex l width) = kernelBins := by
  rw [fromIndex_eq]
  funext q a k
  simp only [kernelBins, directBins, funext directWeight_eq]

/-- 某个模数在指定端点的累计区间，以及从 1 走到该端点的全部窗口证明。 -/
def Checkpoint (q endpoint : ℕ) (state : Array Mass) : Prop :=
  Prefix q endpoint state ∧ CoversSpan q 1 endpoint

theorem checkpoint_start (q : ℕ) : Checkpoint q 1 #[] := by
  constructor
  · intro a ha hc
    simp [lookup, default, psi, classProduct, Finset.prod_filter, Finset.prod_range_succ,
      factor, Mass.covers]
    rfl
  · intro a n _ _ hl hr
    omega

/-- 用一条独立核验的数值等式接续前段，下一段直接引用已证明的具体状态。 -/
theorem checkpoint_extend {q l width : ℕ} {old next : Array Mass}
    (hq : 0 < q) (hl : 0 < l) (prev : Checkpoint q l old)
    (step : modulusStep q l width old = some next) : Checkpoint q (l+width) next := by
  rw [modulusStep, countTotient_eq] at step
  have eqBins : kernelBins = directBins := by
    funext q a k
    simp only [kernelBins, directBins, funext directWeight_eq]
  obtain ⟨hp, hs⟩ := sweep_sound eqBins hq _ l old next hl (by omega) prev.1 step
  refine ⟨hp, ?_⟩
  intro a n ha hc h1 he
  by_cases earlier : n ≤ l
  · exact prev.2 a n ha hc h1 earlier
  · exact hs a n ha hc (by omega) he

theorem checkpoint_bound {q r a n : ℕ} {state : Array Mass} (h : Checkpoint q r state)
    (ha : a < q) (hc : a.Coprime q) (hn : 1 < n) (hr : n ≤ r) : boundAt q a n :=
  h.2 a n ha hc hn hr

theorem bound_from_checkpoints {r : ℕ}
    (allStates : ∀ i < 47, ∃ state, Checkpoint (modulus i) r state)
    (q a n : ℕ) (h5 : 5 < q) (hh : q ≤ 100) (ho : Odd q) (ha : a < q)
    (hc : a.Coprime q) (hn : 1 ≤ n) (hr : n ≤ r) : boundAt q a n := by
  by_cases h1 : n = 1
  · exact verifiedPrefix q a n h5 hh ho ha hc hn (by omega)
  obtain ⟨j, hj⟩ := ho
  have hi : j-3 < 47 := by omega
  have hq : modulus (j-3) = q := by unfold modulus; omega
  obtain ⟨s, hs⟩ := allStates (j-3) hi
  rw [hq] at hs
  exact checkpoint_bound hs ha hc (by omega) hr

private theorem chunks_of_moduli (limit blockSize fuel l : ℕ) (old : Totals)
    (checks : ∀ i < 47, runModulus limit blockSize (modulus i) fuel l (lookup old i) = true) :
    runChunks limit blockSize fuel l old = true := by
  induction fuel generalizing l old with
  | zero => exact checks 0 (by decide)
  | succ fuel ih =>
    by_cases stop : limit ≤ l
    · simp [runChunks, stop]
    let width := min blockSize (limit-l)
    let step := fun i : Fin 47 => modulusStep (modulus i) l width (lookup old i)
    let parts := Array.ofFn step
    let next := parts.map (fun p => p.getD #[])
    have good (i : ℕ) (hi : i < 47) : ∃ v, step ⟨i,hi⟩ = some v ∧
        runModulus limit blockSize (modulus i) fuel (l+width) v = true := by
      have h := checks i hi
      simp only [runModulus, ite_eq_right stop] at h
      cases hs : modulusStep (modulus i) l (min blockSize (limit-l)) (lookup old i) with
      | none => simp only [hs] at h; cases h
      | some v => exact ⟨v, hs, by simpa only [hs] using h⟩
    have ok : (List.range 47).all (fun i => (parts[i]?.join).isSome) = true := by
      apply List.all_eq_true.mpr
      intro i hi
      have hb := List.mem_range.mp hi
      obtain ⟨v, hv, _⟩ := good i hb
      simp only [parts, Array.getElem?_ofFn, hb, ↓reduceDIte, hv, Option.join_some,
        Option.isSome_some]
    have advanceOk : advanceChunk l width old = some next := by
      simp only [advanceChunk, nativeBins_eq_kernel]
      change (if (List.range 47).all (fun i => (parts[i]?.join).isSome) then some next else none) = _
      rw [ite_eq_left ok]
    dsimp only [width] at advanceOk
    simp only [runChunks, ite_eq_right stop, advanceOk]
    apply ih
    intro i hi
    obtain ⟨v, hv, h⟩ := good i hi
    have hn : lookup next i = v := by
      simp only [lookup, next, parts, Array.getElem?_map, Array.getElem?_ofFn, hi, ↓reduceDIte,
        hv, Option.map_some, Option.getD_some]
    rwa [hn]

/-- 各模数的独立证书合成为原检查器的布尔结论。 -/
theorem checkPrefix_of_moduli (limit blockSize : ℕ)
    (h : ∀ i < 47, checkOneModulus limit blockSize i = true) : checkPrefix limit blockSize = true := by
  apply chunks_of_moduli
  intro i hi
  have hz : lookup initial i = (#[] : Array Mass) := by simp [lookup, initial]; rfl
  rw [hz]
  exact h i hi

private theorem chunk_sound {l width : ℕ} {old next : Totals} (hl : 0 < l)
    (hp : AllPrefixes l old) (h : advanceChunk l width old = some next) :
    AllPrefixes (l+width) next ∧ ∀ i < 47, CoversSpan (modulus i) l (l+width) := by
  let run := fun i : Fin 47 => sweep (fromIndex l width (makeIndex l width))
    (modulus i) (modulus i).totient (l+width) (width+1) l (lookup old i)
  let parts := Array.ofFn run
  simp only [advanceChunk, countTotient_eq] at h
  change (if (List.range 47).all (fun i => (parts[i]?.join).isSome) then
    some (parts.map (fun p => p.getD #[])) else none) = some next at h
  split at h
  · rename_i checks
    cases h
    have one (i : ℕ) (hi : i < 47) := List.all_eq_true.mp checks i (List.mem_range.mpr hi)
    have result (i : ℕ) (hi : i < 47) :
        ∃ val, run ⟨i,hi⟩ = some val ∧ Prefix (modulus i) (l+width) val ∧
          CoversSpan (modulus i) l (l+width) := by
      have ho := one i hi
      change (parts[i]?.join).isSome = true at ho
      simp only [parts, Array.getElem?_ofFn, hi, ↓reduceDIte, Option.join_some] at ho
      obtain ⟨val, hv⟩ := Option.isSome_iff_exists.mp ho
      have hs := sweep_sound (fromIndex_eq l width) (q := modulus i)
        (by simp [modulus]) _ l _ val hl (by omega) (hp i hi) hv
      exact ⟨val, hv, hs⟩
    constructor
    · intro i hi
      obtain ⟨val, hv, hs, _⟩ := result i hi
      simpa [lookup, parts, Array.getElem?_map, Array.getElem?_ofFn, hi, hv] using hs
    · intro i hi
      obtain ⟨_, _, _, hs⟩ := result i hi
      exact hs
  · cases h

theorem checkPrefix_sound {limit blockSize : ℕ} (ok : checkPrefix limit blockSize = true)
    (q a n : ℕ) (h5 : 5 < q) (hh : q ≤ 100) (ho : Odd q) (ha : a < q)
    (hc : a.Coprime q) (hn : 1 ≤ n) (hlim : n ≤ limit) : boundAt q a n := by
  by_cases he : n = 1
  · exact verifiedPrefix q a n h5 hh ho ha hc hn (by omega)
  obtain ⟨j, hj⟩ := ho
  let i := j-3
  have hi : i < 47 := by dsimp [i]; omega
  have hm : modulus i = q := by dsimp [modulus, i]; omega
  have loop (width fuel l : ℕ) (old : Totals) (hl : 0 < l) (hlt : l < n)
      (hp : AllPrefixes l old) (h : runChunks limit width fuel l old = true) : boundAt q a n := by
    induction fuel generalizing l old with
    | zero => simp [runChunks] at h; omega
    | succ fuel ih =>
      simp only [runChunks, ite_eq_right (by omega : ¬ limit ≤ l)] at h
      cases hs : advanceChunk l (min width (limit-l)) old with
      | none => simp only [hs] at h; cases h
      | some next =>
        simp only [hs] at h
        obtain ⟨hp', spans⟩ := chunk_sound hl hp hs
        by_cases hb : n ≤ l+min width (limit-l)
        · simpa [hm] using spans i hi a n (hm ▸ ha) (hm ▸ hc) hlt hb
        · exact ih _ next (by omega) (by omega) hp' h
  apply loop _ _ 1 initial (by decide) (by omega) _ ok
  intro i hi a ha hc
  have hz : lookup initial i = (#[] : Array Mass) := by simp [lookup, initial]; rfl
  rw [hz]
  simp [lookup, default, psi, classProduct, Finset.prod_filter, Finset.prod_range_succ,
    factor, Mass.covers]
  rfl

end Count
end GoldbachResearch.Task99
