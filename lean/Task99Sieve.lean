import Task99Grid

namespace GoldbachResearch.Task99

/-- 把分段内每个 p 的倍数标上一个素因子。段首之前的倍数跳过。 -/
private def markMultiples (base p : ℕ) : ℕ → ℕ → Array ℕ → Array ℕ
  | 0, _, arr => arr
  | count + 1, t, arr =>
    let marked := if base ≤ p * t then arr.setIfInBounds (p * t - base) p else arr
    markMultiples base p count (t + 1) marked

private theorem size_markMultiples (base p count t : ℕ) (arr : Array ℕ) :
    (markMultiples base p count t arr).size = arr.size := by
  induction count generalizing t arr with
  | zero => rfl
  | succ k ih => rw [markMultiples, ih]; split <;> simp

private theorem lookup_markMultiples {base p n : ℕ} (hp : 0 < p) (hn : base ≤ n)
    (count t : ℕ) (arr : Array ℕ) (hsize : n - base < arr.size) :
    (markMultiples base p count t arr)[n - base]? =
      if p ∣ n ∧ t ≤ n / p ∧ n / p < t + count then some p else arr[n - base]? := by
  induction count generalizing t arr with
  | zero => simp [markMultiples]
  | succ k ih =>
    let marked := if base ≤ p * t then arr.setIfInBounds (p * t - base) p else arr
    have hs : n - base < marked.size := by dsimp [marked]; split <;> simpa using hsize
    change (markMultiples base p k (t + 1) marked)[n - base]? = _
    rw [ih _ _ hs]
    by_cases he : p * t = n
    · have hd : p ∣ n := ⟨t, he.symm⟩
      have ht : n / p = t := he ▸ Nat.mul_div_cancel_left t hp
      simp [marked, he, hn, hsize, hd, ht]
    · have hm : marked[n - base]? = arr[n - base]? := by
        dsimp [marked]
        split
        · exact Array.getElem?_setIfInBounds_ne (by omega)
        · rfl
      rw [hm]
      by_cases hd : p ∣ n
      · have ht : n / p ≠ t := fun h => he (h ▸ Nat.mul_div_cancel_left' hd)
        simp only [hd, true_and]
        congr 1
        apply propext
        omega
      · simp [hd]

private def markPrime (base size p : ℕ) (arr : Array ℕ) : Array ℕ :=
  let first := max p (base / p)
  let stop := (base + size - 1) / p + 1
  markMultiples base p (stop - first) first arr

private theorem lookup_markPrime {base size p n : ℕ} (hp : 0 < p)
    (hn : base ≤ n) (hend : n < base + size) (arr : Array ℕ) (hs : arr.size = size) :
    (markPrime base size p arr)[n - base]? =
      if p ∣ n ∧ p * p ≤ n then some p else arr[n - base]? := by
  unfold markPrime
  rw [lookup_markMultiples hp hn _ _ _ (by omega)]
  have hlow : base / p ≤ n / p := Nat.div_le_div_right hn
  have hhigh : n / p ≤ (base + size - 1) / p := Nat.div_le_div_right (by omega)
  have hmul : p ≤ n / p ↔ p * p ≤ n := Nat.le_div_iff_mul_le hp
  split <;> split <;> simp_all
  omega

private def sieveDivisors (base size : ℕ) : ℕ → Array ℕ
  | 0 => Array.replicate size 0
  | k + 1 =>
    let prev := sieveDivisors base size k
    if (k + 1).Prime then markPrime base size (k + 1) prev else prev

private theorem size_sieveDivisors (base size k : ℕ) : (sieveDivisors base size k).size = size := by
  induction k with
  | zero => simp [sieveDivisors]
  | succ k ih => simp only [sieveDivisors]; split <;> simp [markPrime, size_markMultiples, ih]

/-- 每个已标出的数有真实素因子；未标出的数排除了所有已处理的小素因子。 -/
private theorem sieveDivisors_spec {base size n : ℕ} (hn : base ≤ n) (hend : n < base + size)
    (k : ℕ) :
    let p := ((sieveDivisors base size k)[n - base]?).getD 0
    (p = 0 ∨ p.Prime ∧ p ∣ n) ∧
    (p = 0 → ∀ r, r.Prime → r ≤ k → r * r ≤ n → ¬ r ∣ n) := by
  induction k with
  | zero =>
    have hj : n - base < size := by omega
    simp [sieveDivisors, hj]
    intro r hr he
    exact (hr.ne_zero he).elim
  | succ k ih =>
    simp only [sieveDivisors]
    split
    · rename_i hp
      rw [lookup_markPrime (by omega) hn hend _ (size_sieveDivisors _ _ _)]
      split
      · rename_i hd
        simp [hp, hd.1]
      · rename_i hmiss
        refine ⟨ih.1, fun hz r hr hle hsq hd => ?_⟩
        by_cases he : r = k + 1
        · exact hmiss ⟨he ▸ hd, he ▸ hsq⟩
        · exact ih.2 hz r hr (by omega) hsq hd
    · rename_i hnp
      refine ⟨ih.1, fun hz r hr hle hsq hd => ?_⟩
      have hne : r ≠ k + 1 := fun he => hnp (he ▸ hr)
      exact ih.2 hz r hr (by omega) hsq hd

private def decodeFactor (p n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else if p = 0 then n else if p ^ Nat.log p n = n then p else 1

private theorem decode_prime_dvd {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) (hn : 1 < n) :
    decodeFactor p n = factor n := by
  rw [factor_eq, decodeFactor, ite_eq_right (by omega), ite_eq_right hp.ne_zero]
  by_cases hpow : IsPrimePow n
  · obtain ⟨r, k, hr, hk, he⟩ := (isPrimePow_nat_iff n).mp hpow
    have hpr := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow (he ▸ hd))
    subst r
    rw [ite_eq_left hpow, ← he, Nat.log_pow hp.one_lt, ite_eq_left rfl, hp.pow_minFac hk.ne']
  · have he : p ^ Nat.log p n ≠ n := by
      intro he
      apply hpow
      refine (isPrimePow_nat_iff n).mpr ⟨p, Nat.log p n, hp, ?_, he⟩
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at he
      omega
    simp [hpow, he]

private theorem decode_sieve {base size n : ℕ} (hn : base ≤ n) (hend : n < base + size) :
    decodeFactor (((sieveDivisors base size (base + size - 1).sqrt)[n - base]?).getD 0) n =
      factor n := by
  have hs := sieveDivisors_spec hn hend (base + size - 1).sqrt
  by_cases hsmall : n ≤ 1
  · simp [decodeFactor, factor, hsmall]
  rcases hs.1 with hz | ⟨hp, hd⟩
  · have hprime : n.Prime := by
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      have hle : n.minFac ≤ (base + size - 1).sqrt := Nat.le_sqrt'.mpr (hsq.trans (by omega))
      exact hs.2 hz n.minFac (Nat.minFac_prime (by omega)) hle
        (by simpa [sq] using hsq) (Nat.minFac_dvd n)
    simp [decodeFactor, hz, hsmall, factor, hprime.minFac_eq]
  · exact decode_prime_dvd hp hd (by omega)

/-- 一段只建一次权重表，全部模数和剩余类都可共用。 -/
def sieveWeights (base size : ℕ) : Array ℕ :=
  let divs := sieveDivisors base size (base + size - 1).sqrt
  Array.ofFn fun i : Fin size => decodeFactor ((divs[i.val]?).getD 0) (base + i.val)

/-- 段外保留直接计算，使同一个权重函数在全部自然数上都正确。 -/
def weightFromBlock (base : ℕ) (arr : Array ℕ) (n : ℕ) : ℕ :=
  if n < base then factor n else
    match arr[n - base]? with
    | some f => f
    | none => factor n

theorem weightFromBlock_eq (base size n : ℕ) :
    weightFromBlock base (sieveWeights base size) n = factor n := by
  by_cases hn : n < base
  · simp [weightFromBlock, hn]
  rw [weightFromBlock, ite_eq_right hn]
  by_cases he : n < base + size
  · have hj : n - base < size := by omega
    simpa [sieveWeights, Array.getElem?_ofFn, hj, Nat.add_sub_of_le (by omega : base ≤ n)] using
      decode_sieve (base := base) (size := size) (n := n) (by omega) he
  · have hj : ¬ n - base < size := by omega
    simp [sieveWeights, hj]

end GoldbachResearch.Task99
