import Mathlib
import Main
import Conjectures.Cuts.Task6a9f17c7684bbd0ea37dee19

noncomputable section

namespace Conjectures.Cuts.PrimePowerPsiBudget

open Real Complex Finset Filter Metric Set MeasureTheory ArithmeticFunction
open scoped BigOperators Topology Classical
open Conjectures.Goldbach.GmUnsmoothPsiApAux

-- 使用已核验模块的导子和、平滑估计、取整界和求和区间转换。
open private phiPrimInt sum_log_conductor_eq primePoleSum smoothed_explicit_sharp_one sum_zeros_all_hadamard
  phiPrimComp ceilDiv avgQHi1e6 primeAvgHi1e6 oddComps99 slabsList checkAllSlabs_true
  log_pow_div_sqrt_antitone avgQ_primeAvg_le sum_range_modEq_eq_psiAP
  from Conjectures.Cuts.Task6a9f17c7684bbd0ea37dee19

-- 以下两条引理沿用上游的显式公式。起点取九万亿，此处平方根至少为三百万。
private lemma smoothedCharBelow (hGRH : GRHHyp) {d : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hd100 : d ≤ 100) (hpf2 : d.primeFactors.card ≤ 2)
    {x y δ T : ℝ} (hx : (9000000000000 : ℝ) ≤ x)
    (hδ_eq : δ = 4 * (d.totient : ℝ) / Real.sqrt x) (hT_eq : T = x ^ 2)
    (hyl : x * Real.exp (-δ) ≤ y) (hyh : y ≤ x * Real.exp δ)
    (χ : DirichletCharacter ℂ d) :
    ∃ Z : Finset ℂ,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χ.primitiveCharacter.LFunction z = 0) ∧
       ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
           ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
         (if χ = 1 then ((y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 : ℝ) : ℂ) else 0)‖ ≤
         Real.sqrt y * (∑ z ∈ Z, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) +
         (50.15 + 7 * Real.log x)) := by
  classical
  set φ : ℝ := (d.totient : ℝ)
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_ge : (3000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hx])
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx_ge]
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd3
  have hφ100 : φ ≤ 100 := by
    dsimp [φ]; exact_mod_cast (Nat.totient_le d).trans hd100
  have hφ0 : 0 < φ := by linarith only [hφ2]
  have hδ0 : 0 < δ := by rw [hδ_eq]; positivity
  have hδ_le : δ ≤ 1 / 100 := by
    rw [hδ_eq, div_le_iff₀ hsx_pos]; nlinarith only [hφ100, hsx_ge]
  have hδ12 : δ ≤ 1 / 2 := by linarith only [hδ_le]
  have hT12 : (10 ^ 12 : ℝ) ≤ T := by rw [hT_eq]; nlinarith only [hx]
  have hT2 : 2 ≤ T := by linarith only [hT12]
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hyl
  have hy2 : 2 ≤ y := by
    have he : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
    nlinarith only [he, hyl, hx, hδ_le]
  have hsy_le : Real.sqrt y ≤ Real.sqrt x * Real.exp (δ / 2) := by
    have hsq : Real.sqrt (x * Real.exp δ) = Real.sqrt x * Real.exp (δ / 2) := by
      rw [Real.sqrt_mul hx0.le]
      congr 1
      refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
      rw [← Real.exp_add]; ring_nf
    rw [← hsq]; exact Real.sqrt_le_sqrt hyh
  have hlogy_ub : Real.log (Real.exp δ * y) ≤ Real.log x + 2 * δ := by
    have hle : Real.exp δ * y ≤ x * Real.exp (2 * δ) := by
      calc Real.exp δ * y ≤ Real.exp δ * (x * Real.exp δ) := mul_le_mul_of_nonneg_left hyh (Real.exp_pos _).le
        _ = x * (Real.exp δ * Real.exp δ) := by ring
        _ = x * Real.exp (2 * δ) := by rw [← Real.exp_add, two_mul]
    calc Real.log (Real.exp δ * y) ≤ Real.log (x * Real.exp (2 * δ)) := Real.log_le_log (by positivity) hle
      _ = Real.log x + 2 * δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlogy_ub2 : Real.log y + δ - 1 / 8 ≤ Real.log x + 2 * δ := by
    have h1 : Real.log y ≤ Real.log x + δ := by
      calc Real.log y ≤ Real.log (x * Real.exp δ) := Real.log_le_log hy0 hyh
        _ = Real.log x + δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith only [h1, hδ0]
  have hlogd_hi : Real.log (d : ℝ) ≤ 4.61 := by
    have h1 : Real.log (d : ℝ) ≤ Real.log (100 : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hd100)
    have h2 := (logLo_le_log_le_logHi (n := 100) (by norm_num)).2
    have h3 : logHi 100 ≤ 4605180 := by decide +kernel
    have h3R : (logHi 100 : ℝ) ≤ 4605180 := by exact_mod_cast h3
    push_cast at h2; linarith only [h1, h2, h3R]
  let M_fn : ℝ := y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2
  have h_one_explicit : ∀ {m : ℕ} [NeZero m], m = 1 → ∀ (ψ : DirichletCharacter ℂ m),
      ∃ Z : Finset ℂ,
        (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ ψ.LFunction z = 0) ∧
        ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * ψ (n : ZMod m)) -
          (M_fn : ℂ) +
          ∑ z ∈ Z, ((analyticOrderNatAt ψ.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ ≤
          32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log T + 6) / (δ ^ 2 * T ^ 2) +
            (50 + 5 * (Real.log y + δ - 1 / 8)) := by
    intro m _ hm ψ
    subst hm
    have hψ : ψ = 1 := by ext z; rw [Subsingleton.elim z 1]; simp
    subst hψ
    exact smoothed_explicit_sharp_one hGRH hy2 hδ0 hδ12 hT2
  set q := χ.conductor
  have : NeZero q := ⟨χ.conductor_ne_zero⟩
  let χq := χ.primitiveCharacter
  have hχq : χq.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hagree : ∀ n : ℕ, Nat.Coprime n d → χ (n : ZMod d) = χq (n : ZMod q) := fun n hn => by
    dsimp [χq]; simpa using (χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime).symm
  have heuler := smoothed_euler_loss χ χq hagree hy2 hδ0
  have heuler_ub : (d.primeFactors.card : ℝ) * Real.log (Real.exp δ * y) ≤ 2 * (Real.log x + 2 * δ) := by
    have hpfR : (d.primeFactors.card : ℝ) ≤ 2 := by exact_mod_cast hpf2
    have hlog_nn : 0 ≤ Real.log (Real.exp δ * y) := Real.log_nonneg (by
      have : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le; nlinarith only [this, hy2])
    exact mul_le_mul hpfR hlogy_ub hlog_nn (by norm_num)
  have hgm_small : ∀ q' : ℕ, q' ≤ d →
      32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q' : ℝ) * T) + 6) / (δ ^ 2 * T ^ 2) ≤ 0.01 := by
    intro q' hq'
    have hexp_d : Real.exp δ ≤ 2 := by
      have h1 := exp_sub_one_le_of_nonneg_le_half hδ0.le hδ12
      nlinarith only [h1, hδ0, hδ_le]
    have hsy_exp : Real.sqrt y * Real.exp (δ / 2) ≤ 2 * Real.sqrt x := by
      calc Real.sqrt y * Real.exp (δ / 2) ≤ Real.sqrt x * Real.exp (δ / 2) * Real.exp (δ / 2) :=
            mul_le_mul_of_nonneg_right hsy_le (Real.exp_pos _).le
        _ = Real.sqrt x * Real.exp δ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ Real.sqrt x * 2 := mul_le_mul_of_nonneg_left hexp_d hsx_pos.le
        _ = 2 * Real.sqrt x := by ring
    have hlog_ub : Real.log ((q' : ℝ) * T) + 6 ≤ x := by
      have hqR : (q' : ℝ) ≤ 100 := by exact_mod_cast (hq'.trans hd100)
      have hlogT : Real.log T ≤ 4 * Real.sqrt x := by
        have hT4 : Real.log T = 4 * Real.log (Real.sqrt x) := by
          rw [hT_eq, ← Real.sq_sqrt hx0.le, show (Real.sqrt x ^ 2) ^ 2 = Real.sqrt x ^ 4 by ring, Real.log_pow]; norm_num
        have h2 := Real.log_le_sub_one_of_pos hsx_pos
        linarith only [hT4, h2]
      have hlogqT : Real.log ((q' : ℝ) * T) ≤ Real.log (100 * T) := by
        rcases eq_or_ne q' 0 with rfl | hqne
        · simp only [Nat.cast_zero, zero_mul, Real.log_zero]; exact Real.log_nonneg (by nlinarith only [hT2])
        · have hqp : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hqne
          exact Real.log_le_log (mul_pos hqp (by positivity)) (mul_le_mul_of_nonneg_right hqR (by positivity))
      have h100T : Real.log (100 * T) = Real.log 100 + Real.log T := Real.log_mul (by norm_num) (by positivity)
      have h100 : Real.log 100 ≤ 100 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)]
      have h4sx : 4 * Real.sqrt x + 106 ≤ x := by
        have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
        nlinarith only [hsq, hsx_ge]
      linarith only [hlogT, hlogqT, h100T, h100, h4sx]
    have hden_ge : 64 * x ^ 3 ≤ δ ^ 2 * T ^ 2 := by
      have h1 : δ ^ 2 * T ^ 2 = (4 * φ) ^ 2 * x ^ 3 := by
        rw [hδ_eq, hT_eq, div_pow, Real.sq_sqrt hx0.le]; field_simp [hx0.ne']
      have h64 : (64 : ℝ) ≤ (4 * φ) ^ 2 := by nlinarith only [hφ2]
      rw [h1]; exact mul_le_mul_of_nonneg_right h64 (pow_nonneg hx0.le 3)
    have hnum_le : 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q' : ℝ) * T) + 6) ≤ 64 * Real.sqrt x * x := by
      have h1 : 32 * (Real.sqrt y * Real.exp (δ / 2)) ≤ 64 * Real.sqrt x := by linarith only [hsy_exp]
      have hlog_nn : 0 ≤ Real.log ((q' : ℝ) * T) + 6 := by
        rcases eq_or_ne q' 0 with rfl | hqne
        · simp
        · have hq1 : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hqne
          have hqT1 : (1 : ℝ) ≤ (q' : ℝ) * T := by nlinarith only [hq1, hT2]
          linarith only [Real.log_nonneg hqT1]
      calc 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q' : ℝ) * T) + 6)
          = (32 * (Real.sqrt y * Real.exp (δ / 2))) * (Real.log ((q' : ℝ) * T) + 6) := by ring
        _ ≤ (64 * Real.sqrt x) * x := mul_le_mul h1 hlog_ub hlog_nn (by positivity)
        _ = 64 * Real.sqrt x * x := by ring
    calc 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q' : ℝ) * T) + 6) / (δ ^ 2 * T ^ 2)
        ≤ (64 * Real.sqrt x * x) / (64 * x ^ 3) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ ≤ 0.01 := by
          rw [div_le_iff₀ (by positivity)]
          have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
          have hx2_big : (10000 : ℝ) ≤ x ^ 2 := by nlinarith only [hx]
          have hx3 : 64 * Real.sqrt x * x ≤ 64 * x ^ 2 := by nlinarith only [hsx_le_x, hx0]
          nlinarith only [hx3, hx2_big, hx]
  have hZs_norm : ∀ (Z : Finset ℂ),
      (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χq.LFunction z = 0) →
      ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ ≤
        Real.sqrt y * ∑ z ∈ Z, (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ := by
    intro Z hZm
    calc ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
        ≤ ∑ z ∈ Z, ‖((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ :=
          norm_sum_le _ _
      _ = Real.sqrt y * ∑ z ∈ Z, (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z hz => ?_
          rcases (hZm z).mp hz with ⟨h0, h1, _, hzero⟩
          have hre := zero_re_eq_half hGRH χq hχq h0 h1 hzero
          rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, norm_cpow_of_re_eq_half hy0 hre]
          ring
  have hnorm3 : ∀ u v w : ℂ, ‖u‖ ≤ ‖u - v‖ + ‖v + w‖ + ‖w‖ := by
    intro u v w
    have h1 : u = (u - v) + (v + w) - w := by ring
    conv_lhs => rw [h1]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  by_cases hχ1 : χ = 1
  · have hq1 : q = 1 := by dsimp [q]; subst hχ1; exact DirichletCharacter.conductor_one
    obtain ⟨Z, hZm, hZb⟩ := h_one_explicit hq1 χq
    refine ⟨Z, hZm, ?_⟩
    rw [ite_eq_left hχ1]
    have hgm1 : 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log T + 6) / (δ ^ 2 * T ^ 2) ≤ 0.01 := by
      simpa using hgm_small 1 (by omega)
    have hzs := hZs_norm Z hZm
    have htri := hnorm3
      ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) - (M_fn : ℂ))
      ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)) - (M_fn : ℂ))
      (∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z)
    rw [sub_sub_sub_cancel_right] at htri
    linarith only [htri, heuler, heuler_ub, hZb, hgm1, hlogy_ub2, hzs, hδ_le]
  · have hq2 : 2 ≤ q := two_le_conductor_of_ne_one χ hχ1
    have hqd : q ≤ d := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
    obtain ⟨Z, hZm, hZb⟩ := smoothed_explicit_sharp hGRH hq2 hqd χq hχq hy2 hδ0 hδ12 hT2
    refine ⟨Z, hZm, ?_⟩
    rw [ite_eq_right hχ1, sub_zero]
    have hgm2 := hgm_small q hqd
    have hlow8 : (3 / 2 : ℝ) * (zeroSumPart12 d 8 + zeroSumPart3 d 8) + 0.01 ≤ 50 := by
      have h1 := zeroSum_bound_8 (qmax := d) (by omega)
      linarith only [h1, hlogd_hi]
    have hzs := hZs_norm Z hZm
    have htri := hnorm3
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d))
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q))
      (∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z)
    linarith only [htri, heuler, heuler_ub, hZb, hgm2, hlow8, hlogy_ub2, hzs, hδ_le]

private lemma psiBoundBelow (hGRH : GRHHyp) {d a : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hodd : Odd d) (hd100 : d ≤ 100) (hpf2 : d.primeFactors.card ≤ 2)
    (ha : Nat.Coprime a d) {x : ℝ} (hx : (9000000000000 : ℝ) ≤ x) :
    let φ : ℝ := (d.totient : ℝ)
    let δ : ℝ := 4 * φ / Real.sqrt x
    let L : ℝ := Real.log (2 / δ)
    let avgQ : ℝ := (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
    |psiAP x d a - x / φ| ≤
      Real.sqrt x * (
        (1 + 0.55 * δ) *
          ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
           0.7286 + 6.688676 / φ + primePoleSum d / φ) +
        (50.15 + 7 * Real.log x) / Real.sqrt x +
        4 * (1 + 1.2 * δ)) := by
  classical
  intro φ δ L avgQ
  have hx0 : 0 < x := by linarith only [hx]
  have hx2 : 2 ≤ x := by linarith only [hx]
  have hsx_ge : (3000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hx])
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx_ge]
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd3
  have hφ100 : φ ≤ 100 := by
    dsimp [φ]; exact_mod_cast (Nat.totient_le d).trans hd100
  have hφ0 : 0 < φ := by linarith only [hφ2]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 / 100 := by
    dsimp [δ]; rw [div_le_iff₀ hsx_pos]; nlinarith only [hφ100, hsx_ge]
  have hδ12 : δ ≤ 1 / 2 := by linarith only [hδ_le]
  set U : ℝ := 2 / δ
  have hU_ge : 10000 ≤ U := by
    dsimp [U, δ]
    rw [le_div_iff₀ (by positivity)]
    have h1 : 4 * φ / Real.sqrt x ≤ 400 / 3000000 := by
      calc 4 * φ / Real.sqrt x ≤ 400 / Real.sqrt x := by gcongr; linarith only [hφ100]
        _ ≤ 400 / 3000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
    linarith only [h1]
  set T : ℝ := x ^ 2
  have hT12 : (10 ^ 12 : ℝ) ≤ T := by dsimp [T]; nlinarith only [hx]
  have hUT : 7 / 5 * U ≤ T := by
    have hU_le_sx : U ≤ Real.sqrt x := by
      dsimp [U, δ]; rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith only [hφ2, hsx_pos]
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
    dsimp [T]; nlinarith only [hU_le_sx, hsx_le_x, hx]
  set Z_core : ℝ :=
    (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
      0.7286 + 6.688676 / φ + primePoleSum d / φ
  let S_ap (y : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else 0
  let M_fn (y : ℝ) : ℝ := y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2
  have hap_y : ∀ y : ℝ, x * Real.exp (-δ) ≤ y → y ≤ x * Real.exp δ →
      |φ * S_ap y - M_fn y| ≤ φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x) := by
    intro y hyl hyh
    have hsy_le : Real.sqrt y ≤ Real.sqrt x * Real.exp (δ / 2) := by
      have hsq : Real.sqrt (x * Real.exp δ) = Real.sqrt x * Real.exp (δ / 2) := by
        rw [Real.sqrt_mul hx0.le]
        congr 1
        refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
        rw [← Real.exp_add]; ring_nf
      rw [← hsq]; exact Real.sqrt_le_sqrt hyh
    have hex_char : ∀ χ : DirichletCharacter ℂ d,
        ∃ Z : Finset ℂ,
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χ.primitiveCharacter.LFunction z = 0) ∧
           ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
               ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
             (if χ = 1 then (M_fn y : ℂ) else 0)‖ ≤
             Real.sqrt y * (∑ z ∈ Z, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) +
             (50.15 + 7 * Real.log x)) := fun χ => by
      obtain ⟨Z, hZ1, hZ2⟩ := smoothedCharBelow hGRH hd3 hd100 hpf2 hx rfl rfl hyl hyh χ
      refine ⟨Z, hZ1, ?_⟩
      convert hZ2
    choose Zf hZf using hex_char
    have hZ_all_sum := sum_zeros_all_hadamard hGRH hd3 hodd hd100 hδ0 hδ12 hU_ge hT12 hUT Zf (fun χ => (hZf χ).1)
    dsimp only at hZ_all_sum
    have hZ_core_nn : 0 ≤ φ * Z_core := by
      have hnn : 0 ≤ ∑ χ : DirichletCharacter ℂ d,
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) :=
        Finset.sum_nonneg fun χ _ => Finset.sum_nonneg fun z _ => by positivity
      have hle : 0 ≤ (1 + δ ^ 2 / 8) * (φ * Z_core) := hnn.trans hZ_all_sum
      have hc8 : 0 < 1 + δ ^ 2 / 8 := by positivity
      nlinarith only [hle, hc8]
    have hfac_le : Real.sqrt y * (1 + δ ^ 2 / 8) ≤ Real.sqrt x * (1 + 0.55 * δ) := by
      have hexp2 : Real.exp (δ / 2) ≤ 1 + δ / 2 + (δ / 2) ^ 2 := by
        have h1 := exp_sub_one_le_of_nonneg_le_half (u := δ / 2) (by linarith only [hδ0]) (by linarith only [hδ_le])
        linarith only [h1]
      have hprod : Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ 1 + 0.55 * δ := by
        have h1 : Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ (1 + δ / 2 + (δ / 2) ^ 2) * (1 + δ ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right hexp2 (by positivity)
        have hexp_alg : (1 + δ / 2 + (δ / 2) ^ 2) * (1 + δ ^ 2 / 8) =
            1 + δ / 2 + (3 / 8) * δ ^ 2 + (1 / 16) * δ ^ 3 + (1 / 32) * δ ^ 4 := by ring
        have hd2 : δ ^ 2 ≤ δ / 100 := by nlinarith only [hδ0, hδ_le]
        have hd3 : δ ^ 3 ≤ δ / 10000 := by nlinarith only [hδ0, hδ_le, hd2]
        have hd4 : δ ^ 4 ≤ δ / 1000000 := by nlinarith only [hδ0, hδ_le, hd3]
        linarith only [h1, hexp_alg, hd2, hd3, hd4, hδ0]
      calc Real.sqrt y * (1 + δ ^ 2 / 8)
          ≤ (Real.sqrt x * Real.exp (δ / 2)) * (1 + δ ^ 2 / 8) := mul_le_mul_of_nonneg_right hsy_le (by positivity)
        _ = Real.sqrt x * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8)) := by ring
        _ ≤ Real.sqrt x * (1 + 0.55 * δ) := mul_le_mul_of_nonneg_left hprod hsx_pos.le
    have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have horth := smooth_orthogonality (d := d) ha y δ
    have hS_ap_eq : ((φ * S_ap y - M_fn y : ℝ) : ℂ) =
        ∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ *
          ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
           if χ = 1 then (M_fn y : ℂ) else 0) := by
      have hSapC : ((φ * S_ap y : ℝ) : ℂ) =
          (d.totient : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            if Nat.ModEq d n a then
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ)
            else 0 := by
        dsimp [φ, S_ap]; push_cast; congr 1
        refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> simp
      have ha1 : (1 : DirichletCharacter ℂ d) (a : ZMod d)⁻¹ = 1 := by
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a d).mpr ha
        have hinv : IsUnit (a : ZMod d)⁻¹ := by rw [← hu, ZMod.inv_coe_unit]; exact (u⁻¹).isUnit
        exact MulChar.one_apply hinv
      have hM_sum : ∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ * (if χ = 1 then (M_fn y : ℂ) else 0) =
          (M_fn y : ℂ) := by
        rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ d)]
        · rw [ha1, one_mul, ite_eq_left rfl]
        · intro χ _ hne; rw [ite_eq_right hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Complex.ofReal_sub, hSapC, horth]
      simp_rw [mul_sub, Finset.sum_sub_distrib, hM_sum]
    have habs_norm : |φ * S_ap y - M_fn y| = ‖((φ * S_ap y - M_fn y : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [habs_norm, hS_ap_eq]
    calc ‖∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ *
            ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
                ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
             if χ = 1 then (M_fn y : ℂ) else 0)‖
        ≤ ∑ χ : DirichletCharacter ℂ d, ‖χ (a : ZMod d)⁻¹ *
            ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
                ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
             if χ = 1 then (M_fn y : ℂ) else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ χ : DirichletCharacter ℂ d,
            (Real.sqrt y * (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
              ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) +
             (50.15 + 7 * Real.log x)) := by
          refine Finset.sum_le_sum fun χ _ => ?_
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (a : ZMod d)⁻¹)).trans (hZf χ).2
      _ = Real.sqrt y * (∑ χ : DirichletCharacter ℂ d,
            (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
             ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖)) +
          φ * (50.15 + 7 * Real.log x) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard_univ, nsmul_eq_mul]
      _ ≤ Real.sqrt y * ((1 + δ ^ 2 / 8) * (φ * Z_core)) + φ * (50.15 + 7 * Real.log x) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hZ_all_sum (Real.sqrt_nonneg y)) le_rfl
      _ = (Real.sqrt y * (1 + δ ^ 2 / 8)) * (φ * Z_core) + φ * (50.15 + 7 * Real.log x) := by ring
      _ ≤ (Real.sqrt x * (1 + 0.55 * δ)) * (φ * Z_core) + φ * (50.15 + 7 * Real.log x) := by
          exact add_le_add (mul_le_mul_of_nonneg_right hfac_le hZ_core_nn) le_rfl
      _ = φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x) := by
          field_simp [hsx_pos.ne']
  -- 合并上下两个平滑中心的估计。
  have hsw := smoothPhi_ap_sandwich hx2 hδ0 d a
  have hsinh_eq : ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 =
      ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / (2 * (δ / 2))) ^ 2 := by ring
  have hsinh_lo : 1 ≤ ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 := by
    rw [hsinh_eq]; exact sinh_div_sq_ge_one (by linarith only [hδ0])
  have hsinh_hi : ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 ≤ 1 + δ ^ 2 / 8 := by
    rw [hsinh_eq]
    have h := sinh_div_sq_le (u := δ / 2) (by linarith only [hδ0]) (by linarith only [hδ_le])
    linarith only [h, show (δ / 2) ^ 2 / 2 = δ ^ 2 / 8 by ring]
  have hxd_eq : x * δ = 4 * φ * Real.sqrt x := by
    dsimp [δ]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    rw [mul_div_assoc', div_eq_iff hsx_pos.ne', mul_assoc, hsq]
    ring
  rw [abs_le]
  constructor
  · -- 取较小的中心。
    have hy_lo := hap_y (x * Real.exp (-δ)) le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hδ0])) hx0.le)
    have hlow1 := (abs_le.mp hy_lo).1
    have hM_lo : x * (1 - δ) ≤ M_fn (x * Real.exp (-δ)) := by
      dsimp [M_fn]
      have he : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
      have h1 : x * (1 - δ) ≤ x * Real.exp (-δ) := mul_le_mul_of_nonneg_left he hx0.le
      calc x * (1 - δ) ≤ x * Real.exp (-δ) * 1 := by linarith only [h1]
        _ ≤ x * Real.exp (-δ) * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsinh_lo (by positivity)
    have hS_le_psi : S_ap (x * Real.exp (-δ)) ≤ psiAP x d a := hsw.1
    have hφS_le : φ * S_ap (x * Real.exp (-δ)) ≤ φ * psiAP x d a := mul_le_mul_of_nonneg_left hS_le_psi hφ0.le
    have hcomb : -(φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ))) ≤
        φ * psiAP x d a - x := by
      have h4_le : x * δ ≤ φ * Real.sqrt x * (4 * (1 + 1.2 * δ)) := by
        rw [hxd_eq]
        have hpos : 0 < φ * Real.sqrt x := mul_pos hφ0 hsx_pos
        nlinarith only [hpos, hδ0]
      linarith only [hlow1, hM_lo, hφS_le, h4_le]
    have hdiv := div_le_div_of_nonneg_right hcomb hφ0.le
    have hlhs : -(φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ))) / φ =
        -(Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ))) := by
      field_simp [hφ0.ne']
    have hrhs : (φ * psiAP x d a - x) / φ = psiAP x d a - x / φ := by field_simp [hφ0.ne']
    linarith only [hdiv, hlhs, hrhs]
  · -- 取较大的中心。
    have hy_hi := hap_y (x * Real.exp δ) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx0.le) le_rfl
    have hhi1 := (abs_le.mp hy_hi).2
    have hM_hi : M_fn (x * Real.exp δ) ≤ x + x * δ * (1 + 1.2 * δ) := by
      dsimp [M_fn]
      have he : Real.exp δ ≤ 1 + δ + δ ^ 2 := by
        have := exp_sub_one_le_of_nonneg_le_half hδ0.le hδ12; linarith
      have h1 : Real.exp δ * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 ≤
          (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) :=
        mul_le_mul he hsinh_hi (by positivity) (by positivity)
      have h2 : (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) ≤ 1 + δ * (1 + 1.2 * δ) := by
        have hd3 : δ ^ 3 ≤ δ ^ 2 / 100 := by nlinarith only [hδ0, hδ_le]
        have hd4 : δ ^ 4 ≤ δ ^ 2 / 10000 := by nlinarith only [hδ0, hδ_le, hd3]
        linarith only [hd3, hd4, sq_nonneg δ, show (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) =
            1 + δ + (9 / 8) * δ ^ 2 + (1 / 8) * δ ^ 3 + (1 / 8) * δ ^ 4 by ring]
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hx0.le
      linarith only [h3, show x * (Real.exp δ * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2) =
          x * Real.exp δ * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 by ring]
    have hpsi_le_S : psiAP x d a ≤ S_ap (x * Real.exp δ) := hsw.2
    have hφpsi_le : φ * psiAP x d a ≤ φ * S_ap (x * Real.exp δ) := mul_le_mul_of_nonneg_left hpsi_le_S hφ0.le
    have hcomb : φ * psiAP x d a - x ≤
        φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ)) := by
      have h4_eq : x * δ * (1 + 1.2 * δ) = φ * Real.sqrt x * (4 * (1 + 1.2 * δ)) := by rw [hxd_eq]; ring
      linarith only [hhi1, hM_hi, hφpsi_le, h4_eq]
    have hdiv := div_le_div_of_nonneg_right hcomb hφ0.le
    have hlhs : (φ * psiAP x d a - x) / φ = psiAP x d a - x / φ := by field_simp [hφ0.ne']
    have hrhs : (φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ))) / φ =
        Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ)) := by
      field_simp [hφ0.ne']
    linarith only [hdiv, hlhs, hrhs]

-- 分段算式沿用上游的单向取整，将目标分母收紧为 3361。
private def checkTightSlab (xl xr d : ℕ) : Bool :=
  let ph := d.totient
  let c := 4 * ph
  let sx_lo := Nat.sqrt xl
  let sx_hi := isqrtHi xr
  let target := (sx_lo * 10 ^ 12) / (3361 * logHi xl)
  let Q := avgQHi1e6 d
  let P := primeAvgHi1e6 d
  let L_hi := logHi (2 * sx_hi) - logLo c
  let t_quad := ceilDiv (159156 * L_hi * L_hi + 318311 * Q * L_hi) (10 ^ 12)
  let t_linQ := ceilDiv (628000 * Q) (10 ^ 6)
  let t_pole := ceilDiv 6688676 ph
  let t_linL := (486500 * L_hi) / (10 ^ 6)
  let Z_core := t_quad + t_linQ + t_pole + P - t_linL - 728600
  let Z_tot := Z_core + ceilDiv (55 * c * Z_core) (100 * sx_lo)
  let extra := ceilDiv (50150000 + 7 * logHi xr) sx_lo
  let smooth := 4000000 + ceilDiv (4800000 * c) sx_lo
  decide (
    (d.divisors.filter Nat.Prime).card ≤ 2 ∧
    0 ≤ (∑ f ∈ d.divisors, if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)) ∧
    logLo c ≤ logHi (2 * sx_hi) ∧
    t_linL + 728600 ≤ t_quad + t_linQ + t_pole + P ∧
    Z_tot + extra + smooth ≤ target)

private lemma tightSlabs :
    ∀ s ∈ slabsList, ∀ d ∈ oddComps99, checkTightSlab s.1 s.2 d = true := by decide +kernel

-- 以区间两端的整数证书控制段内的每个整数。
private lemma slabOfCheck (hGRH : GRHHyp) {d a n xl xr : ℕ}
    (hd3 : 3 ≤ d) (hd99 : d ≤ 99) (hodd : Odd d) (ha : Nat.Coprime a d)
    (hxl : 9000000000000 ≤ xl) (hxl_n : xl ≤ n) (hn_xr : n ≤ xr)
    (hchk : checkTightSlab xl xr d = true) :
    |psiAP (n : ℝ) d a - (n : ℝ) / (d.totient : ℝ)| ≤ (n : ℝ) / ((3361 : ℝ) * Real.log (n : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  simp only [checkTightSlab, decide_eq_true_eq] at hchk
  obtain ⟨hpf_card, hnum_nn, hL_ok, hZ_ok, herr_ok⟩ := hchk
  have hpf2 : d.primeFactors.card ≤ 2 := by
    have hpf_eq : d.primeFactors = d.divisors.filter Nat.Prime := by
      ext p; simp only [Nat.mem_primeFactors, Finset.mem_filter, Nat.mem_divisors]; tauto
    rwa [hpf_eq]
  set x : ℝ := (n : ℝ)
  have hx9 : (9000000000000 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (show 9000000000000 ≤ n by omega)
  have hmain := psiBoundBelow hGRH hd3 hodd (by omega) hpf2 ha hx9
  dsimp only at hmain
  set φ : ℝ := (d.totient : ℝ)
  set ph : ℕ := d.totient
  set c : ℕ := 4 * ph
  set δ : ℝ := 4 * φ / Real.sqrt x
  set L : ℝ := Real.log (2 / δ)
  set avgQ : ℝ := (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
  set sx_lo : ℕ := Nat.sqrt xl
  set sx_hi : ℕ := isqrtHi xr
  have hph2 : 2 ≤ ph := totient_ge_two_of_three_le hd3
  have hφ0 : 0 < φ := by dsimp [φ]; exact_mod_cast (by omega : 0 < ph)
  have hxl0 : 0 < xl := by omega
  have hxr0 : 0 < xr := by omega
  have hxl_x : (xl : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hxl_n
  have hx_xr : x ≤ (xr : ℝ) := by dsimp [x]; exact_mod_cast hn_xr
  have hsx_lo_pos : 0 < sx_lo := Nat.sqrt_pos.mpr hxl0
  have hsx_lo_le : (sx_lo : ℝ) ≤ Real.sqrt x :=
    (isqrt_le_sqrt xl).trans (Real.sqrt_le_sqrt hxl_x)
  have hsx_le_hi : Real.sqrt x ≤ (sx_hi : ℝ) :=
    (Real.sqrt_le_sqrt hx_xr).trans (sqrt_le_isqrtHi xr)
  have hsx_pos : 0 < Real.sqrt x := lt_of_lt_of_le (by exact_mod_cast hsx_lo_pos) hsx_lo_le
  have hsx_hi_pos : 0 < (sx_hi : ℝ) := lt_of_lt_of_le hsx_pos hsx_le_hi
  have hceil : ∀ a b : ℕ, 0 < b → (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
    intro a b hb
    rw [div_le_iff₀ (by exact_mod_cast hb)]
    have hlt := Nat.lt_div_mul_add (a := a + b - 1) hb
    have hle : a ≤ ceilDiv a b * b := by unfold ceilDiv; omega
    exact_mod_cast hle
  obtain ⟨hQ_le, hP_le⟩ := avgQ_primeAvg_le hd3 hd99 hnum_nn
  have hQ_nn : 0 ≤ avgQ := by
    dsimp [avgQ]
    rw [← (sum_log_conductor_eq (d := d)).1]
    exact div_nonneg (Finset.sum_nonneg fun χ _ => Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero)) hφ0.le

  set L_hi : ℕ := logHi (2 * sx_hi) - logLo c
  have hL_le : L ≤ (L_hi : ℝ) / 10 ^ 6 := by
    have h2δ : 2 / δ = 2 * Real.sqrt x / (c : ℝ) := by
      dsimp [δ, c, ph, φ]; push_cast; field_simp [hsx_pos.ne', hφ0.ne']
    have hle : 2 / δ ≤ ((2 * sx_hi : ℕ) : ℝ) / (c : ℝ) := by
      rw [h2δ]; push_cast; gcongr
    have hlog1 : L ≤ Real.log ((2 * sx_hi : ℕ) : ℝ) - Real.log (c : ℝ) := by
      have h2sx_ne : ((2 * sx_hi : ℕ) : ℝ) ≠ 0 := by push_cast; positivity
      have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
      dsimp [L]
      calc Real.log (2 / δ) ≤ Real.log (((2 * sx_hi : ℕ) : ℝ) / (c : ℝ)) :=
            Real.log_le_log (by positivity) hle
        _ = Real.log ((2 * sx_hi : ℕ) : ℝ) - Real.log (c : ℝ) := Real.log_div h2sx_ne hc_ne
    have hsx_hi_1 : 1 ≤ sx_hi := by
      have h1 : (1 : ℝ) ≤ (sx_hi : ℝ) := by
        have hsq1 : (1 : ℝ) ≤ Real.sqrt (xr : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ xr))
        exact hsq1.trans (sqrt_le_isqrtHi xr)
      exact_mod_cast h1
    have ha := (logLo_le_log_le_logHi (n := 2 * sx_hi) (by omega)).2
    have hb := (logLo_le_log_le_logHi (n := c) (by omega)).1
    have hsub : (L_hi : ℝ) = (logHi (2 * sx_hi) : ℝ) - (logLo c : ℝ) := by
      dsimp [L_hi]; rw [Nat.cast_sub hL_ok]
    rw [hsub]; linarith only [hlog1, ha, hb]
  have hL_ge2 : (2 : ℝ) ≤ L := by
    have h2δ_ge : (100 : ℝ) ≤ 2 / δ := by
      dsimp [δ]
      rw [le_div_iff₀ (by positivity)]
      have hφ100 : φ ≤ 100 := by dsimp [φ]; exact_mod_cast (Nat.totient_le d).trans (by omega)
      have hsx13 : (3000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hx9])
      have h1 : 4 * φ / Real.sqrt x ≤ 400 / 3000000 := by
        calc 4 * φ / Real.sqrt x ≤ 400 / Real.sqrt x := by gcongr; linarith only [hφ100]
          _ ≤ 400 / 3000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx13
      linarith only [h1]
    have hlog100 : (2 : ℝ) ≤ Real.log 100 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h2e : Real.exp 2 ≤ (3 : ℝ) ^ 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
      linarith only [h2e]
    exact hlog100.trans (Real.log_le_log (by norm_num) h2δ_ge)

  set Q_hi : ℕ := avgQHi1e6 d
  set P_hi : ℕ := primeAvgHi1e6 d
  set t_quad : ℕ := ceilDiv (159156 * L_hi * L_hi + 318311 * Q_hi * L_hi) (10 ^ 12)
  set t_linQ : ℕ := ceilDiv (628000 * Q_hi) (10 ^ 6)
  set t_pole : ℕ := ceilDiv 6688676 ph
  set t_linL : ℕ := (486500 * L_hi) / (10 ^ 6)
  set Z_core_N : ℕ := t_quad + t_linQ + t_pole + P_hi - t_linL - 728600
  have hpi_inv1 : 1 / Real.pi ≤ 318311 / 10 ^ 6 := by
    calc 1 / Real.pi ≤ 1 / 3.141592 := one_div_le_one_div_of_le (by norm_num) Real.pi_gt_d6.le
      _ ≤ 318311 / 10 ^ 6 := by norm_num
  have hpi_inv2 : 1 / (2 * Real.pi) ≤ 159156 / 10 ^ 6 := by
    calc 1 / (2 * Real.pi) ≤ 1 / (2 * 3.141592) := one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_d6])
      _ ≤ 159156 / 10 ^ 6 := by norm_num
  set Z_core_R : ℝ := (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
      0.7286 + 6.688676 / φ + primePoleSum d / φ
  have hZcore_le : Z_core_R ≤ (Z_core_N : ℝ) / 10 ^ 6 := by
    have hL_mono : (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L ≤
        (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) -
        0.4865 * ((L_hi : ℝ) / 10 ^ 6) := by
      have hdL : 0 ≤ (L_hi : ℝ) / 10 ^ 6 - L := by linarith
      have hslope : 0 ≤ (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) + (1 / Real.pi) * avgQ - 0.4865 := by
        have hinv_lo : 1 / (3.1416 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos Real.pi_lt_d4.le
        have h1 : (1 / (2 * Real.pi)) * 4 ≤ (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : (1 / (2 * Real.pi)) * 4 = 2 * (1 / Real.pi) := by ring
        have h3 : 0 ≤ (1 / Real.pi) * avgQ := by positivity
        linarith only [hinv_lo, h1, h2, h3]
      have hprod := mul_nonneg hslope hdL
      linarith only [hprod, show ((1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) + (1 / Real.pi) * avgQ - 0.4865) *
          ((L_hi : ℝ) / 10 ^ 6 - L) =
          ((1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) -
           0.4865 * ((L_hi : ℝ) / 10 ^ 6)) -
          ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L) by ring]
    have hquad_le : (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) ≤
        (t_quad : ℝ) / 10 ^ 6 := by
      have h1 : (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 ≤ (159156 / 10 ^ 6 : ℝ) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 :=
        mul_le_mul_of_nonneg_right hpi_inv2 (by positivity)
      have h2 : (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) ≤
          (318311 / 10 ^ 6 : ℝ) * ((Q_hi : ℝ) / 10 ^ 6) * ((L_hi : ℝ) / 10 ^ 6) := by
        have ha := mul_le_mul hpi_inv1 hQ_le hQ_nn (by norm_num)
        exact mul_le_mul_of_nonneg_right ha (by positivity)
      have hcd := hceil (159156 * L_hi * L_hi + 318311 * Q_hi * L_hi) (10 ^ 12) (by norm_num)
      push_cast at hcd
      have hcd1 : (159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12 ≤ (t_quad : ℝ) := by
        dsimp only [t_quad]; norm_num at hcd ⊢; exact hcd
      have heq : (159156 / 10 ^ 6 : ℝ) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 +
          (318311 / 10 ^ 6 : ℝ) * ((Q_hi : ℝ) / 10 ^ 6) * ((L_hi : ℝ) / 10 ^ 6) =
          ((159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12) / 10 ^ 6 := by ring
      have hcd' : ((159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12) / 10 ^ 6 ≤
          (t_quad : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd1 (by norm_num)
      linarith only [h1, h2, heq, hcd']
    have hlinQ_le : 0.6280 * avgQ ≤ (t_linQ : ℝ) / 10 ^ 6 := by
      have h1 : 0.6280 * avgQ ≤ 0.6280 * ((Q_hi : ℝ) / 10 ^ 6) := mul_le_mul_of_nonneg_left hQ_le (by norm_num)
      have hcd := hceil (628000 * Q_hi) (10 ^ 6) (by norm_num)
      push_cast at hcd
      have hcd1 : (628000 * (Q_hi : ℝ)) / 10 ^ 6 ≤ (t_linQ : ℝ) := by
        dsimp only [t_linQ]; norm_num at hcd ⊢; exact hcd
      have hcd' : ((628000 * (Q_hi : ℝ)) / 10 ^ 6) / 10 ^ 6 ≤ (t_linQ : ℝ) / 10 ^ 6 :=
        div_le_div_of_nonneg_right hcd1 (by norm_num)
      linarith only [h1, hcd', show 0.6280 * ((Q_hi : ℝ) / 10 ^ 6) = ((628000 * (Q_hi : ℝ)) / 10 ^ 6) / 10 ^ 6 by ring]
    have hpole_le : 6.688676 / φ ≤ (t_pole : ℝ) / 10 ^ 6 := by
      have hcd := hceil 6688676 ph (by omega)
      have hcd' : ((6688676 : ℝ) / (ph : ℝ)) / 10 ^ 6 ≤ (t_pole : ℝ) / 10 ^ 6 :=
        div_le_div_of_nonneg_right hcd (by norm_num)
      have : 6.688676 / φ = ((6688676 : ℝ) / (ph : ℝ)) / 10 ^ 6 := by dsimp [φ, ph]; ring
      linarith only [hcd', this]
    have hlinL_ge : (t_linL : ℝ) / 10 ^ 6 ≤ 0.4865 * ((L_hi : ℝ) / 10 ^ 6) := by
      have hdm : ((t_linL : ℝ) * (10 ^ 6 : ℝ)) ≤ (486500 * L_hi : ℕ) := by
        exact_mod_cast Nat.div_mul_le_self (486500 * L_hi) (10 ^ 6)
      push_cast at hdm; linarith only [hdm]
    have hZN_cast : (Z_core_N : ℝ) = (t_quad : ℝ) + (t_linQ : ℝ) + (t_pole : ℝ) + (P_hi : ℝ) - (t_linL : ℝ) - 728600 := by
      dsimp [Z_core_N]
      have h1 : t_linL ≤ t_quad + t_linQ + t_pole + P_hi := by omega
      have h2 : 728600 ≤ t_quad + t_linQ + t_pole + P_hi - t_linL := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring
    rw [hZN_cast]
    dsimp [Z_core_R]
    linarith only [hL_mono, hquad_le, hlinQ_le, hpole_le, hP_le, hlinL_ge]

  have hδ_hi : δ ≤ (c : ℝ) / (sx_lo : ℝ) := by
    dsimp [δ, c, ph, φ]; push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hsx_lo_pos) hsx_lo_le
  have hZtot_le : (1 + 0.55 * δ) * Z_core_R ≤ ((Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℕ) : ℝ) / 10 ^ 6 := by
    have h1 : (1 + 0.55 * δ) * Z_core_R ≤ (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) := by
      have hfa : 1 + 0.55 * δ ≤ 1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ)) := by linarith only [hδ_hi]
      have hzn : 0 ≤ (Z_core_N : ℝ) / 10 ^ 6 := by positivity
      calc (1 + 0.55 * δ) * Z_core_R ≤ (1 + 0.55 * δ) * ((Z_core_N : ℝ) / 10 ^ 6) :=
            mul_le_mul_of_nonneg_left hZcore_le (by positivity)
        _ ≤ (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) :=
            mul_le_mul_of_nonneg_right hfa hzn
    have hcd := hceil (55 * c * Z_core_N) (100 * sx_lo) (by positivity)
    push_cast at hcd ⊢
    have hcd' : ((55 * (c : ℝ) * (Z_core_N : ℝ)) / (100 * (sx_lo : ℝ))) / 10 ^ 6 ≤
        (ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) =
        (Z_core_N : ℝ) / 10 ^ 6 + ((55 * (c : ℝ) * (Z_core_N : ℝ)) / (100 * (sx_lo : ℝ))) / 10 ^ 6 by ring]
  have hextra_le : (50.15 + 7 * Real.log x) / Real.sqrt x ≤ (ceilDiv (50150000 + 7 * logHi xr) sx_lo : ℝ) / 10 ^ 6 := by
    have hlogx : Real.log x ≤ (logHi xr : ℝ) / 10 ^ 6 := by
      have h1 : Real.log x ≤ Real.log (xr : ℝ) := Real.log_le_log (by positivity) hx_xr
      have h2 := (logLo_le_log_le_logHi (n := xr) (by omega)).2
      linarith only [h1, h2]
    have h1 : (50.15 + 7 * Real.log x) / Real.sqrt x ≤ (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) := by
      calc (50.15 + 7 * Real.log x) / Real.sqrt x
          ≤ (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / Real.sqrt x := by gcongr
        _ ≤ (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hsx_lo_pos) hsx_lo_le
    have hcd := hceil (50150000 + 7 * logHi xr) sx_lo hsx_lo_pos
    push_cast at hcd
    have hcd' : ((50150000 + 7 * (logHi xr : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 ≤
        (ceilDiv (50150000 + 7 * logHi xr) sx_lo : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) =
        ((50150000 + 7 * (logHi xr : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 by ring]
  have hsmooth_le : 4 * (1 + 1.2 * δ) ≤ ((4000000 + ceilDiv (4800000 * c) sx_lo : ℕ) : ℝ) / 10 ^ 6 := by
    have h1 : 4 * (1 + 1.2 * δ) ≤ 4 + 4.8 * ((c : ℝ) / (sx_lo : ℝ)) := by linarith only [hδ_hi]
    have hcd := hceil (4800000 * c) sx_lo hsx_lo_pos
    push_cast at hcd ⊢
    have hcd' : ((4800000 * (c : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 ≤
        (ceilDiv (4800000 * c) sx_lo : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show 4 + 4.8 * ((c : ℝ) / (sx_lo : ℝ)) =
        (4000000 : ℝ) / 10 ^ 6 + ((4800000 * (c : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 by ring]
  have htarget_le : (((sx_lo * 10 ^ 12) / (3361 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 ≤ Real.sqrt x / (3361 * Real.log x) := by
    have hlogxl_hi := (logLo_le_log_le_logHi (n := xl) (by omega)).2
    have hlogxl_pos : 0 < Real.log (xl : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < xl))
    have hlogxl_2 : (2 : ℝ) ≤ Real.log (xl : ℝ) := by
      have : (100 : ℝ) ≤ (xl : ℝ) := by exact_mod_cast (by omega : 100 ≤ xl)
      have h100 : (2 : ℝ) ≤ Real.log 100 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have : Real.exp 2 ≤ (3 : ℝ) ^ 2 := by
          rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
        linarith
      exact h100.trans (Real.log_le_log (by norm_num) this)
    have hanti : Real.log x / Real.sqrt x ≤ Real.log (xl : ℝ) / Real.sqrt (xl : ℝ) := by
      simpa only [pow_one] using log_pow_div_sqrt_antitone (k := 1) le_rfl (by exact_mod_cast hxl0)
        (by norm_num; exact hlogxl_2) hxl_x
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlogxl_pos (Real.log_le_log (by exact_mod_cast hxl0) hxl_x)
    have hrec : Real.sqrt (xl : ℝ) / Real.log (xl : ℝ) ≤ Real.sqrt x / Real.log x := by
      rw [div_le_div_iff₀ hlogxl_pos hlogx_pos]
      have h1 := (div_le_div_iff₀ hsx_pos (Real.sqrt_pos.mpr (by exact_mod_cast hxl0))).mp hanti
      linarith only [h1]
    have hdm : (((sx_lo * 10 ^ 12) / (3361 * logHi xl) : ℕ) : ℝ) * ((3361 * logHi xl : ℕ) : ℝ) ≤ ((sx_lo * 10 ^ 12 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (sx_lo * 10 ^ 12) (3361 * logHi xl)
    have hlogHi_pos : 0 < (logHi xl : ℝ) := by
      have h1 : (0 : ℝ) < (logHi xl : ℝ) / 1000000 := lt_of_lt_of_le hlogxl_pos hlogxl_hi
      linarith only [h1]
    have hstep1 : (((sx_lo * 10 ^ 12) / (3361 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 ≤ (sx_lo : ℝ) / (3361 * ((logHi xl : ℝ) / 10 ^ 6)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      push_cast at hdm; linarith only [hdm]
    have hstep2 : (sx_lo : ℝ) / (3361 * ((logHi xl : ℝ) / 10 ^ 6)) ≤ Real.sqrt (xl : ℝ) / (3361 * Real.log (xl : ℝ)) := by
      calc (sx_lo : ℝ) / (3361 * ((logHi xl : ℝ) / 10 ^ 6))
          ≤ Real.sqrt (xl : ℝ) / (3361 * ((logHi xl : ℝ) / 10 ^ 6)) :=
            div_le_div_of_nonneg_right (isqrt_le_sqrt xl) (by positivity)
        _ ≤ Real.sqrt (xl : ℝ) / (3361 * Real.log (xl : ℝ)) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by linarith only [hlogxl_hi])
    have hstep3 : Real.sqrt (xl : ℝ) / (3361 * Real.log (xl : ℝ)) ≤ Real.sqrt x / (3361 * Real.log x) := by
      rw [mul_comm 3361 (Real.log (xl : ℝ)), mul_comm 3361 (Real.log x), ← div_div, ← div_div]
      exact div_le_div_of_nonneg_right hrec (by norm_num)
    exact hstep1.trans (hstep2.trans hstep3)
  have herr_R :
      ((Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℕ) : ℝ) / 10 ^ 6 +
      (ceilDiv (50150000 + 7 * logHi xr) sx_lo : ℝ) / 10 ^ 6 +
      ((4000000 + ceilDiv (4800000 * c) sx_lo : ℕ) : ℝ) / 10 ^ 6 ≤
      (((sx_lo * 10 ^ 12) / (3361 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 := by
    have herr_nat : (Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) +
        ceilDiv (50150000 + 7 * logHi xr) sx_lo + (4000000 + ceilDiv (4800000 * c) sx_lo) : ℝ) ≤
        (((sx_lo * 10 ^ 12) / (3361 * logHi xl) : ℕ) : ℝ) := by exact_mod_cast herr_ok
    push_cast at herr_nat ⊢
    linarith only [herr_nat]
  have hcomb_err :
      (1 + 0.55 * δ) * Z_core_R + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ) ≤
      Real.sqrt x / (3361 * Real.log x) := by
    linarith only [hZtot_le, hextra_le, hsmooth_le, herr_R, htarget_le]
  have hfinal := mul_le_mul_of_nonneg_left hcomb_err hsx_pos.le
  have hsq_eq : Real.sqrt x * (Real.sqrt x / (3361 * Real.log x)) = x / (3361 * Real.log x) := by
    rw [mul_div_assoc', Real.mul_self_sqrt (by positivity)]
  rw [hsq_eq] at hfinal
  exact hmain.trans hfinal

-- 上游八段的覆盖可复用同一个分段引理。
private lemma slabBound (hGRH : GRHHyp) {d a n : ℕ}
    (hd3 : 3 ≤ d) (hd99 : d ≤ 99) (hodd : Odd d) (hnp : ¬ Nat.Prime d)
    (ha : Nat.Coprime a d) (hn_lo : 10000000000000 ≤ n) (hn_hi : n ≤ 110000000000000) :
    |psiAP (n : ℝ) d a - (n : ℝ) / (d.totient : ℝ)| ≤ (n : ℝ) / ((3361 : ℝ) * Real.log (n : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  have hd_mem : d ∈ oddComps99 := by
    have hmod : d % 2 = 1 := by rcases hodd with ⟨k, hk⟩; omega
    exact checkAllSlabs_true.2 d (Finset.mem_Icc.mpr ⟨hd3, hd99⟩) ⟨hmod, hnp⟩

  have hex_slab : ∃ s ∈ slabsList, s.1 ≤ n ∧ n ≤ s.2 ∧ 10000000000000 ≤ s.1 := by
    by_cases h1 : n ≤ 10400000000000
    · exact ⟨(10000000000000, 10400000000000), by simp [slabsList], hn_lo, h1, le_rfl⟩
    by_cases h2 : n ≤ 11000000000000
    · exact ⟨(10400000000000, 11000000000000), by simp [slabsList], by omega, h2, by norm_num⟩
    by_cases h3 : n ≤ 12000000000000
    · exact ⟨(11000000000000, 12000000000000), by simp [slabsList], by omega, h3, by norm_num⟩
    by_cases h4 : n ≤ 14000000000000
    · exact ⟨(12000000000000, 14000000000000), by simp [slabsList], by omega, h4, by norm_num⟩
    by_cases h5 : n ≤ 18000000000000
    · exact ⟨(14000000000000, 18000000000000), by simp [slabsList], by omega, h5, by norm_num⟩
    by_cases h6 : n ≤ 26000000000000
    · exact ⟨(18000000000000, 26000000000000), by simp [slabsList], by omega, h6, by norm_num⟩
    by_cases h7 : n ≤ 45000000000000
    · exact ⟨(26000000000000, 45000000000000), by simp [slabsList], by omega, h7, by norm_num⟩
    exact ⟨(45000000000000, 110000000000000), by simp [slabsList], by omega, hn_hi, by norm_num⟩
  obtain ⟨⟨xl, xr⟩, hslab_mem, hxl_n, hn_xr, hxl13⟩ := hex_slab
  dsimp only at hxl_n hn_xr hxl13
  have hchk := tightSlabs (xl, xr) hslab_mem d hd_mem
  exact slabOfCheck hGRH hd3 hd99 hodd ha (by omega) hxl_n hn_xr hchk

-- 在无上界区间对显式估计的四项分别使用单调性。
private lemma tailBound (hGRH : GRHHyp) {d a n : ℕ}
    (hd3 : 3 ≤ d) (hd99 : d ≤ 99) (ha : Nat.Coprime a d) (hn : 110000000000000 ≤ n) :
    |psiAP (n : ℝ) d a - (n : ℝ) / (d.totient : ℝ)| ≤ (n : ℝ) / ((3361 : ℝ) * Real.log (n : ℝ)) := by
  set x : ℝ := (n : ℝ)
  set x0 : ℝ := (110000000000000 : ℝ)
  have hx0_le : x0 ≤ x := by dsimp [x0, x]; exact_mod_cast hn
  have hx0_pos : 0 < x0 := by positivity
  have hx_pos : 0 < x := lt_of_lt_of_le hx0_pos hx0_le
  have hx100 : (100 : ℝ) ≤ x := by linarith only [hx0_le]
  have hgm := Conjectures.Goldbach.GmUnsmoothPsiAp hGRH x d a hx100 hd3 ha
  have hlogx0_bounds := logLo_le_log_le_logHi (n := 110000000000000) (by norm_num)
  have hlogx0_lo : (32.331 : ℝ) ≤ Real.log x0 := by
    have h1 : 32331491 ≤ logLo 110000000000000 := by decide +kernel
    have h1R : (32331491 : ℝ) ≤ (logLo 110000000000000 : ℝ) := by exact_mod_cast h1
    have h2 : (logLo 110000000000000 : ℝ) / 1000000 ≤ Real.log x0 := by simpa [x0] using hlogx0_bounds.1
    linarith only [h1R, h2]
  have hlogx0_hi : Real.log x0 ≤ (32.332 : ℝ) := by
    have h1 : logHi 110000000000000 ≤ 32331542 := by decide +kernel
    have h1R : (logHi 110000000000000 : ℝ) ≤ 32331542 := by exact_mod_cast h1
    have h2 : Real.log x0 ≤ (logHi 110000000000000 : ℝ) / 1000000 := by simpa [x0] using hlogx0_bounds.2
    linarith only [h1R, h2]
  have hlogx_pos : 0 < Real.log x := by
    have := Real.log_le_log hx0_pos hx0_le
    linarith only [this, hlogx0_lo]
  have hlogd_hi : Real.log (d : ℝ) ≤ (4.596 : ℝ) := by
    have h1 : Real.log (d : ℝ) ≤ Real.log (99 : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hd99)
    have h2 := (logLo_le_log_le_logHi (n := 99) (by norm_num)).2
    have h3 : logHi 99 ≤ 4595128 := by decide +kernel
    have h3R : (logHi 99 : ℝ) ≤ 4595128 := by exact_mod_cast h3
    push_cast at h2; linarith only [h1, h2, h3R]
  have hsqx0 : (10488088 : ℝ) ≤ Real.sqrt x0 := Real.le_sqrt_of_sq_le (by norm_num [x0])
  have hanti1 : Real.log x / Real.sqrt x ≤ Real.log x0 / Real.sqrt x0 := by
    simpa only [pow_one] using
      log_pow_div_sqrt_antitone (k := 1) le_rfl hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hanti2 : (Real.log x) ^ 2 / Real.sqrt x ≤ (Real.log x0) ^ 2 / Real.sqrt x0 :=
    log_pow_div_sqrt_antitone (k := 2) (by norm_num) hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hanti3 : (Real.log x) ^ 3 / Real.sqrt x ≤ (Real.log x0) ^ 3 / Real.sqrt x0 :=
    log_pow_div_sqrt_antitone (k := 3) (by norm_num) hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hq1 : Real.log x0 / Real.sqrt x0 ≤ 32.332 / 10488088 := by
    calc Real.log x0 / Real.sqrt x0 ≤ 32.332 / Real.sqrt x0 := by gcongr
      _ ≤ 32.332 / 10488088 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have hq2 : (Real.log x0) ^ 2 / Real.sqrt x0 ≤ 32.332 ^ 2 / 10488088 := by
    have hsq_le : (Real.log x0) ^ 2 ≤ 32.332 ^ 2 := by nlinarith only [hlogx0_lo, hlogx0_hi]
    calc (Real.log x0) ^ 2 / Real.sqrt x0 ≤ 32.332 ^ 2 / Real.sqrt x0 := by gcongr
      _ ≤ 32.332 ^ 2 / 10488088 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have hq3 : (Real.log x0) ^ 3 / Real.sqrt x0 ≤ 32.332 ^ 3 / 10488088 := by
    have hcb_le : (Real.log x0) ^ 3 ≤ 32.332 ^ 3 :=
      pow_le_pow_left₀ (by linarith only [hlogx0_lo]) hlogx0_hi 3
    calc (Real.log x0) ^ 3 / Real.sqrt x0 ≤ 32.332 ^ 3 / Real.sqrt x0 := by gcongr
      _ ≤ 32.332 ^ 3 / 10488088 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have ht1 : (Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) ≤ (32.332 ^ 3 / 10488088) / (8 * 3.1415) := by
    calc (Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi)
        ≤ (32.332 ^ 3 / 10488088) / (8 * Real.pi) :=
          div_le_div_of_nonneg_right (hanti3.trans hq3) (by positivity)
      _ ≤ (32.332 ^ 3 / 10488088) / (8 * 3.1415) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht2 : Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) ≤
      4.596 * (32.332 ^ 2 / 10488088) / (2 * 3.1415) := by
    have hnum : Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤ 4.596 * (32.332 ^ 2 / 10488088) :=
      mul_le_mul hlogd_hi (hanti2.trans hq2) (by positivity) (by norm_num)
    calc Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi)
        ≤ (4.596 * (32.332 ^ 2 / 10488088)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (4.596 * (32.332 ^ 2 / 10488088)) / (2 * 3.1415) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht3 : (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤ (3 / 4 : ℝ) * (32.332 ^ 2 / 10488088) :=
    mul_le_mul_of_nonneg_left (hanti2.trans hq2) (by norm_num)
  have ht4 : (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x) ≤
      (1 / 2 : ℝ) * 4.596 * (32.332 / 10488088) := by
    have h1 : (1 / 2 : ℝ) * Real.log (d : ℝ) ≤ (1 / 2 : ℝ) * 4.596 := by linarith only [hlogd_hi]
    exact mul_le_mul h1 (hanti1.trans hq1) (by positivity) (by norm_num)
  have hratio : 3361 * ((Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) +
      Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) +
      (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) +
      (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x)) ≤ 1 := by
    linarith only [ht1, ht2, ht3, ht4]
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hden_pos : 0 < (3361 : ℝ) * Real.log x := by positivity
  have hgm_le : Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
      Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
      (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) ≤ x / ((3361 : ℝ) * Real.log x) := by
    rw [le_div_iff₀ hden_pos]
    have hlhs : Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) * ((3361 : ℝ) * Real.log x) =
        x * (3361 * ((Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) +
          Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) +
          (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) +
          (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x))) := by
      have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      field_simp [hsqx_pos.ne', Real.pi_ne_zero]
      nlinarith only [hsq2]
    rw [hlhs]
    nlinarith only [hratio, hx_pos]
  exact hgm.trans hgm_le

-- 由于对数与平方根之比在此处递减，一个端点就能控制无穷区间。
private lemma logCapacity {x : ℝ} (hx : 1000000000000 ≤ x) :
    36000 * Real.log x ≤ Real.sqrt x := by
  have hx0 : 0 < x := by linarith only [hx]
  have hb := logLo_le_log_le_logHi (n := 1000000000000) (by norm_num)
  have hlo : 2000000 ≤ logLo 1000000000000 := by decide +kernel
  have hhi : logHi 1000000000000 ≤ 27700000 := by decide +kernel
  have hloR : (2000000 : ℝ) ≤ (logLo 1000000000000 : ℝ) := by exact_mod_cast hlo
  have hhiR : (logHi 1000000000000 : ℝ) ≤ 27700000 := by exact_mod_cast hhi
  have hbaseLo : (2 : ℝ) ≤ Real.log 1000000000000 := by
    push_cast at hb
    linarith only [hb.1, hloR]
  have hbaseHi : Real.log (1000000000000 : ℝ) ≤ 27.7 := by
    push_cast at hb
    linarith only [hb.2, hhiR]
  have hratio : Real.log x / Real.sqrt x ≤
      Real.log (1000000000000 : ℝ) / Real.sqrt 1000000000000 := by
    simpa only [pow_one] using log_pow_div_sqrt_antitone (k := 1) le_rfl
      (by norm_num : (0 : ℝ) < 1000000000000)
      (by simpa only [Nat.cast_one, mul_one] using hbaseLo) hx
  have hroot : Real.sqrt (1000000000000 : ℝ) = 1000000 := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by norm_num : (0 : ℝ) ≤ 1000000000000)
      (by norm_num : (0 : ℝ) ≤ 1000000)).2
    norm_num
  rw [hroot] at hratio
  have hsmall : Real.log x / Real.sqrt x ≤ 1 / 36000 := by
    linarith only [hratio, hbaseHi]
  linarith only [(div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mp hsmall]

private lemma reserveLog {x : ℝ} (hx : 1000000000000 ≤ x) :
    x / (3361 * Real.log x) ≤ x / (3360 * Real.log x) - Real.log x := by
  have hx0 : 0 < x := by linarith only [hx]
  have hlog : 0 < Real.log x := Real.log_pos (by linarith only [hx])
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 36000 * Real.log x) (logCapacity hx) 2
  rw [Real.sq_sqrt hx0.le] at hsq
  apply (le_sub_iff_add_le).2
  apply (le_div_iff₀ (by positivity : 0 < 3360 * Real.log x)).2
  have heq : (x / (3361 * Real.log x) + Real.log x) * (3360 * Real.log x) =
      x * (3360 / 3361) + 3360 * (Real.log x) ^ 2 := by
    field_simp [hlog.ne'] <;> ring
  rw [heq]
  nlinarith only [hsq, sq_nonneg (Real.log x)]

-- 此结论独立于小区间的数值定理，并且包含中段的左端点。
theorem highRange (q a n : ℕ) (hq3 : 3 ≤ q) (hq99 : q ≤ 99) (hodd : Odd q)
    (hnp : ¬Nat.Prime q) (hcop : a.Coprime q) (hn : 10000000000000 ≤ n) :
    |∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k -
        (n : ℝ) / (q.totient : ℝ)| ≤ (n : ℝ) / (3360 * Real.log (n : ℝ)) - Real.log (n : ℝ) := by
  have hGRH : GRHHyp := fun N _ χ s hre hne => LFunction_ne_zero_of_half_lt_re N χ s hre hne
  rw [sum_range_modEq_eq_psiAP n q a]
  apply le_trans (b := (n : ℝ) / (3361 * Real.log (n : ℝ)))
  · by_cases htail : 110000000000000 ≤ n
    · exact tailBound hGRH hq3 hq99 hcop htail
    · exact slabBound hGRH hq3 hq99 hodd hnp hcop hn (by omega)
  · exact reserveLog (by exact_mod_cast (show 1000000000000 ≤ n by omega))

-- 每行记录起点和两个内部分点，三段共同以十万亿为右端点。
private def nearGrid (q : ℕ) : ℕ × ℕ × ℕ :=
  if q = 9 then (9430000000000, 9460000000000, 9680000000000)
  else if q = 25 then (9090000000000, 9140000000000, 9500000000000)
  else if q = 27 then (9210000000000, 9240000000000, 9450000000000)
  else (9040000000000, 9080000000000, 9360000000000)

def analyticStart (q : ℕ) : ℕ := (nearGrid q).1

private lemma nearChecks :
    ∀ q ∈ ([9, 25, 27, 49] : List ℕ),
      let t := nearGrid q
      3 ≤ q ∧ q ≤ 99 ∧ Odd q ∧ ¬ Nat.Prime q ∧
      9000000000000 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      checkTightSlab t.1 t.2.1 q = true ∧ checkTightSlab t.2.1 t.2.2 q = true ∧
      checkTightSlab t.2.2 10000000000000 q = true := by decide +kernel

-- 对每个模数从表中起点开始均无需小区间定理。
theorem primePowerHighRange (q a n : ℕ) (hq : q ∈ ([9, 25, 27, 49] : List ℕ))
    (hcop : a.Coprime q) (hn : analyticStart q ≤ n) :
    |∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k -
        (n : ℝ) / (q.totient : ℝ)| ≤ (n : ℝ) / (3360 * Real.log (n : ℝ)) - Real.log (n : ℝ) := by
  obtain ⟨h3, h99, ho, hp, h0, h1, h2, hc1, hc2, hc3⟩ := nearChecks q hq
  by_cases ht : 10000000000000 ≤ n
  · exact highRange q a n h3 h99 ho hp hcop ht
  change (nearGrid q).1 ≤ n at hn
  have hGRH : GRHHyp := fun N _ χ s hre hne => LFunction_ne_zero_of_half_lt_re N χ s hre hne
  rw [sum_range_modEq_eq_psiAP n q a]
  refine le_trans ?_ (reserveLog (by exact_mod_cast (show 1000000000000 ≤ n by omega)))
  by_cases hleft : n ≤ (nearGrid q).2.1
  · exact slabOfCheck hGRH h3 h99 ho hcop h0 hn hleft hc1
  by_cases hmid : n ≤ (nearGrid q).2.2
  · exact slabOfCheck hGRH h3 h99 ho hcop (h0.trans h1) (by omega) hmid hc2
  · exact slabOfCheck hGRH h3 h99 ho hcop ((h0.trans h1).trans h2) (by omega) (by omega) hc3

private lemma primePowerModuli {q : ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51) (ho : Odd q)
    (hnp : ¬ Nat.Prime q) (hpow : ∃ p k : ℕ, Nat.Prime p ∧ 0 < k ∧ q = p ^ k) :
    q ∈ ([9, 25, 27, 49] : List ℕ) := by
  have htable : ∀ d ∈ Finset.Icc 3 51, d % 2 = 1 → ¬ Nat.Prime d →
      d.primeFactors.card = 1 → d ∈ ([9, 25, 27, 49] : List ℕ) := by decide +kernel
  apply htable q (Finset.mem_Icc.mpr ⟨h3, h51⟩) (by obtain ⟨k, hk⟩ := ho; omega) hnp
  obtain ⟨p, k, hp, hk, rfl⟩ := hpow
  rw [Nat.primeFactors_pow p (by omega : k ≠ 0), hp.primeFactors, Finset.card_singleton]

private lemma smallRangeBudget {x : ℝ} (hx : 1000000000000 ≤ x) :
    (10.7 : ℝ) * Real.sqrt x ≤ x / (3360 * Real.log x) - Real.log x := by
  have hx0 : 0 < x := by linarith only [hx]
  have hlog : 0 < Real.log x := Real.log_pos (by linarith only [hx])
  refine le_trans ?_ (reserveLog hx)
  apply (le_div_iff₀ (by positivity : 0 < 3361 * Real.log x)).2
  have hm := mul_le_mul_of_nonneg_left (logCapacity hx) (Real.sqrt_nonneg x)
  nlinarith only [hm, Real.mul_self_sqrt hx0.le, mul_nonneg (Real.sqrt_nonneg x) hlog.le]

-- 直接数值路线只需证明表中四个半开区间的原误差预算。
theorem of_local_bounds
    (hcert : ∀ q ∈ ([9, 25, 27, 49] : List ℕ), ∀ a n : ℕ,
      a < q → a.Coprime q → 1000000000000 ≤ n → n < analyticStart q →
      |∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k -
        (n : ℝ) / (q.totient : ℝ)| ≤ (n : ℝ) / (3360 * Real.log (n : ℝ)) - Real.log (n : ℝ)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (51 : ℕ) → Odd x1 → ¬Nat.Prime x1 → (∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ (0 : ℕ) < x9 ∧ x1 = x8 ^ x9) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - Real.log ↑x3) := by
  intro q a n h3 h51 ho hnp hp ha hcop hn
  have hq := primePowerModuli h3 h51 ho hnp hp
  by_cases hh : analyticStart q ≤ n
  · exact primePowerHighRange q a n hq hcop hh
  · exact hcert q hq a n ha hcop (by exact hn) (Nat.lt_of_not_ge hh)

-- 使用等差数列筛选的非负项得到单调性。
private def exactPsi (q a n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k

private lemma exactPsi_mono (q a : ℕ) {u v : ℕ} (h : u ≤ v) :
    exactPsi q a u ≤ exactPsi q a v := by
  unfold exactPsi
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.range_mono (by omega))
  · intro k _ _
    exact ArithmeticFunction.vonMangoldt_nonneg

-- 相邻节点间的步长由当前节点和欧拉函数给出，末段截在解析区间的起点。
def nextNode (q u : ℕ) : ℕ :=
  min (analyticStart q) (u + q.totient * u / 128000)

inductive MeshNode (q : ℕ) : ℕ → Prop where
  | first : MeshNode q 1000000000000
  | step {u : ℕ} : MeshNode q u → u < analyticStart q → MeshNode q (nextNode q u)

private lemma meshCover {q n : ℕ} (hφ : 0 < q.totient) (hbase : 1000000000000 ≤ n)
    (hstop : n < analyticStart q) :
    ∃ u v : ℕ, MeshNode q u ∧ MeshNode q v ∧ u ≤ n ∧ n ≤ v ∧
      128000 * v ≤ 128000 * u + q.totient * u := by
  classical
  let nodes := (Finset.Icc 1000000000000 n).filter (MeshNode q)
  have hmem : 1000000000000 ∈ nodes :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hbase⟩, MeshNode.first⟩
  have hne : nodes.Nonempty := ⟨_, hmem⟩
  let u := nodes.max' hne
  have hu : u ∈ nodes := nodes.max'_mem hne
  obtain ⟨huI, hnode⟩ := Finset.mem_filter.mp hu
  obtain ⟨hu0, hun⟩ := Finset.mem_Icc.mp huI
  let v := nextNode q u
  have huv : u < v := by
    have hm : 1 * u ≤ q.totient * u := Nat.mul_le_mul_right u hφ
    have hd : 0 < q.totient * u / 128000 := Nat.div_pos (by omega) (by norm_num)
    exact lt_min (hun.trans_lt hstop) (by omega)
  have hvnode : MeshNode q v := MeshNode.step hnode (hun.trans_lt hstop)
  have hnv : n ≤ v := by
    by_contra! hv
    have hh : v ∈ nodes := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hv.le⟩, hvnode⟩
    have hle : v ≤ u := Finset.le_max' nodes v hh
    omega
  refine ⟨u, v, hnode, hvnode, hun, hnv, ?_⟩
  calc 128000 * v ≤ 128000 * (u + q.totient * u / 128000) :=
      Nat.mul_le_mul_left _ (min_le_right _ _)
    _ = 128000 * u + (q.totient * u / 128000) * 128000 := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.div_mul_le_self _ _) _

private lemma betweenNodes {q a u v n : ℕ} (hφ : 0 < q.totient) (hφhi : q.totient ≤ 99)
    (hun : u ≤ n) (hnv : n ≤ v) (hw : 128000 * v ≤ 128000 * u + q.totient * u)
    (hu : |exactPsi q a u - (u : ℝ) / q.totient| ≤ (u : ℝ) / 500000)
    (hv : |exactPsi q a v - (v : ℝ) / q.totient| ≤ (v : ℝ) / 500000) :
    |exactPsi q a n - (n : ℝ) / q.totient| ≤ (n : ℝ) / 101000 := by
  have hp : (0 : ℝ) < q.totient := by exact_mod_cast hφ
  have hu0 : (0 : ℝ) ≤ (u : ℝ) := by positivity
  have hh : (q.totient : ℝ) ≤ 99 := by exact_mod_cast hφhi
  have hwR : 128000 * (v : ℝ) ≤ 128000 * (u : ℝ) + (q.totient : ℝ) * (u : ℝ) := by exact_mod_cast hw
  have hw' : ((v : ℝ) - (u : ℝ)) / q.totient ≤ (u : ℝ) / 128000 := by
    apply (div_le_iff₀ hp).2
    linarith only [hwR]
  have hclose : (v : ℝ) ≤ 1.001 * (u : ℝ) := by
    linarith only [hwR, mul_le_mul_of_nonneg_right hh hu0, hu0]
  have hl : (u : ℝ) ≤ (n : ℝ) := by exact_mod_cast hun
  have hr : (n : ℝ) ≤ (v : ℝ) := by exact_mod_cast hnv
  have hleft := (div_le_div_of_nonneg_right (sub_le_sub_right hr (u : ℝ)) hp.le).trans hw'
  have hright := (div_le_div_of_nonneg_right (sub_le_sub_left hl (v : ℝ)) hp.le).trans hw'
  rw [sub_div] at hleft hright
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp hu).1, exactPsi_mono q a hun, hleft, hl, hu0]
  · linarith only [(abs_le.mp hv).2, exactPsi_mono q a hnv, hright, hclose, hl, hu0]

private lemma meshBudget {n : ℕ} (hlo : 1000000000000 ≤ n) (hhi : n ≤ 10000000000000) :
    (n : ℝ) / 101000 ≤ (n : ℝ) / (3360 * Real.log (n : ℝ)) - Real.log (n : ℝ) := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have h13 := (logLo_le_log_le_logHi (n := 10000000000000) (by norm_num)).2
  have hnat : logHi 10000000000000 ≤ 30000000 := by decide +kernel
  have hmono := Real.log_le_log hpos (by exact_mod_cast hhi : (n : ℝ) ≤ (10000000000000 : ℕ))
  have h30 : Real.log (n : ℝ) ≤ 30 := by
    refine hmono.trans (h13.trans ?_)
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000)).2 (by norm_num; exact hnat)
  refine le_trans ?_ (reserveLog (by exact_mod_cast hlo))
  exact div_le_div_of_nonneg_left hpos.le (by positivity) (by linarith only [h30])

-- 每个节点仅需核验一个有理误差界。
theorem of_mesh
    (hcert : ∀ q ∈ ([9, 25, 27, 49] : List ℕ), ∀ a n : ℕ,
      a < q → a.Coprime q → MeshNode q n →
      |(∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) -
        (n : ℝ) / q.totient| ≤ (n : ℝ) / 500000) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (51 : ℕ) → Odd x1 → ¬Nat.Prime x1 → (∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ (0 : ℕ) < x9 ∧ x1 = x8 ^ x9) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - Real.log ↑x3) := by
  apply of_local_bounds
  intro q hq a n ha hcop hlo hhi
  have ht : ∀ d ∈ ([9, 25, 27, 49] : List ℕ),
      0 < d.totient ∧ d.totient ≤ 99 ∧ analyticStart d ≤ 10000000000000 := by decide +kernel
  obtain ⟨hφ, hφhi, he⟩ := ht q hq
  obtain ⟨u, v, h1, h2, hun, hnv, hw⟩ := meshCover hφ hlo hhi
  exact (betweenNodes hφ hφhi hun hnv hw (hcert q hq a u ha hcop h1)
      (hcert q hq a v ha hcop h2)).trans (meshBudget hlo (hhi.le.trans he))



-- 小区间的唯一外部前提与第 99 题的完整命题相同。
theorem of_task99
    (h99 : ∀ (q a n : ℕ), 5 < q → q ≤ 100 → Odd q → a < q → a.Coprime q →
      1 ≤ n → n ≤ (10 : ℕ) ^ 13 →
      |∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k -
        (n : ℝ) / (q.totient : ℝ)| ≤ 1.745 * Real.sqrt (n : ℝ)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (51 : ℕ) → Odd x1 → ¬Nat.Prime x1 → (∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ (0 : ℕ) < x9 ∧ x1 = x8 ^ x9) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - Real.log ↑x3) := by
  apply of_local_bounds
  intro q hq a n ha hcop hn hsmall
  have ht : ∀ d ∈ ([9, 25, 27, 49] : List ℕ), 5 < d ∧ d ≤ 100 ∧ Odd d ∧
      analyticStart d ≤ (10 : ℕ) ^ 13 := by decide +kernel
  obtain ⟨h5, h100, ho, h13⟩ := ht q hq
  have he := h99 q a n h5 h100 ho ha hcop (by omega) (hsmall.le.trans h13)
  refine he.trans (le_trans ?_ (smallRangeBudget (by exact_mod_cast hn)))
  exact mul_le_mul_of_nonneg_right (by norm_num : (1.745 : ℝ) ≤ 10.7) (Real.sqrt_nonneg _)

end Conjectures.Cuts.PrimePowerPsiBudget
end
