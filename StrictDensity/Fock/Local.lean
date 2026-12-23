/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Abstract.Amalgam
public import FockHypersurfaces.Gauge
public import FockHypersurfaces.Kernel
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
public import TauCeti.Analysis.Complex.UniformLimit

/-!
# Local estimates of weighted holomorphic functions

The sub-mean value property (Lemma 3.1), the pluriharmonic gauge of a weight on all balls around a
point, equicontinuity of `|f| e^{-φ}`, and the Bessel bounds of Corollary 3.2.

## Implementation notes

* The gradient estimate (15) of the paper is replaced by the equicontinuity statement
  `exists_abs_sub_le`, proved with a modulus of continuity of `φ - Re H` (`exists_modulus`).
* No case distinction on the dimension: where a nonnegative upper bound of the weight is needed,
  `M` is replaced by `max M 0` (`FH.IsWeight.max_zero`).
* The constant of interpolation comes from Baire's theorem on `ℓ^p(Λ)` and Montel's theorem.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

/-- The upper bound of a weight may be replaced by a nonnegative one. -/
theorem _root_.FH.IsWeight.max_zero {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) :
    IsWeight m (max M 0) φ :=
  ⟨hφ.continuous, hφ.pos, hφ.le_integral, fun χ hχ h0 v ↦ (hφ.integral_le χ hχ h0 v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      (integral_nonneg h0))⟩

/-- A `C²` function with the pointwise bounds on its Levi form is a weight. -/
theorem isWeight_of_levi_mem {m M : ℝ} {φ : Cn n → ℝ} (hm : 0 < m) (hφ : ContDiff ℝ 2 φ)
    (h : ∀ z v, levi φ z v ∈ Icc (m * ‖v‖ ^ 2) (M * ‖v‖ ^ 2)) : IsWeight m M φ := by
  have hint : ∀ g χ : Cn n → ℝ, Continuous g → IsTest univ χ → Integrable fun z ↦ g z * χ z :=
    fun g χ hg hχ ↦ (hg.mul hχ.contDiff.continuous).integrable_of_hasCompactSupport
      hχ.hasCompactSupport.mul_left
  refine ⟨hφ.continuous, hm, fun χ hχ h0 v ↦ ?_, fun χ hχ h0 v ↦ ?_⟩
  · rw [integral_mul_levi isOpen_univ hφ.contDiffOn hχ v, ← integral_const_mul]
    exact integral_mono (hint _ χ continuous_const hχ) (hint _ χ (continuous_levi hφ v) hχ)
      fun z ↦ mul_le_mul_of_nonneg_right (h z v).1 (h0 z)
  · rw [integral_mul_levi isOpen_univ hφ.contDiffOn hχ v, ← integral_const_mul]
    exact integral_mono (hint _ χ (continuous_levi hφ v) hχ) (hint _ χ continuous_const hχ)
      fun z ↦ mul_le_mul_of_nonneg_right (h z v).2 (h0 z)

/-- A weight is a uniform limit of smooth weights with the same bounds. -/
theorem exists_smooth_weight {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ ψ : Cn n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ IsWeight m M ψ ∧
      (∀ z v, levi ψ z v ∈ Icc (m * ‖v‖ ^ 2) (M * ‖v‖ ^ 2)) ∧ ∀ z, |ψ z - φ z| ≤ δ := by
  obtain ⟨r, hr, hrδ⟩ : ∃ r : ℝ, 0 < r ∧ max M 0 * r ^ 2 ≤ δ := by
    have h1 : (0 : ℝ) < max M 0 + 1 := by positivity
    refine ⟨√(δ / (max M 0 + 1)), Real.sqrt_pos.2 (div_pos hδ h1), ?_⟩
    rw [Real.sq_sqrt (div_pos hδ h1).le, mul_div_assoc', div_le_iff₀ h1]
    nlinarith
  obtain ⟨k, hk⟩ := exists_isCutoff n (half_pos hr) (half_lt_self hr)
  have hK := hk.integral_pos (half_pos hr)
  have hkt := hk.isTest.to_univ
  have hsm : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ (∫ ζ, k ζ)⁻¹ * avg k φ x :=
    contDiff_const.mul (contDiff_avg hkt hφ.continuous.locallyIntegrable)
  have hlevi : ∀ z v, levi (fun x ↦ (∫ ζ, k ζ)⁻¹ * avg k φ x) z v ∈
      Icc (m * ‖v‖ ^ 2) (M * ‖v‖ ^ 2) := fun z v ↦
    hφ.levi_inv_mul_avg_mem hkt (fun ζ ↦ (hk.mem_Icc ζ).1) hK z v
  refine ⟨_, hsm, isWeight_of_levi_mem hφ.pos (hsm.of_le (by norm_cast)) hlevi, hlevi,
    fun z ↦ abs_inv_mul_sub_le hK ?_⟩
  refine ((hφ.max_zero).abs_avg_sub_le (le_max_right _ _) hk z).trans ?_
  exact mul_le_mul_of_nonneg_right hrδ hK.le

/-- **Lemma 3.1**, formula (14): the weighted sub-mean value property. -/
theorem exists_submean (n : ℕ) (M : ℝ) {r p : ℝ} (hr : 0 < r) (hp : 0 < p) :
    ∃ C : ℝ≥0, ∀ (m : ℝ) (φ : Cn n → ℝ), IsWeight m M φ → ∀ (f : Cn n → ℂ) (z : Cn n),
      DifferentiableOn ℂ f (ball z r) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ^ p ≤
          C * ∫⁻ w in ball z r, ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ^ p := by
  obtain ⟨k, hk⟩ := exists_isCutoff n (half_pos hr) (half_lt_self hr)
  have hK := hk.integral_pos (half_pos hr)
  set M' := max M 0
  set A : ℝ := Real.exp (p * M' * r ^ 2) * Real.exp (2 * p) / ∫ ζ, k ζ with hA
  refine ⟨A.toNNReal, fun m φ hφ f z hf ↦ ?_⟩
  obtain ⟨ψ, hψ, -, hlevi, hclose⟩ := exists_smooth_weight hφ.max_zero one_pos
  set I := ∫⁻ w in ball z r, ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ^ p
  have hsub := weighted_submean (M := M') (p := p) (le_max_right _ _) hp hk.isCircledKernel hf
    (hψ.of_le (by norm_cast)).contDiffOn fun x _ v ↦ (hlevi x v).2
  have hcomp : ∀ w (a b : ℝ), a - b ≤ 1 → (‖f w‖ * Real.exp (-b)) ^ p ≤
      Real.exp p * (‖f w‖ * Real.exp (-a)) ^ p := fun w a b hab ↦ by
    have h1 : ‖f w‖ * Real.exp (-b) ≤ Real.exp 1 * (‖f w‖ * Real.exp (-a)) := by
      rw [mul_left_comm, ← Real.exp_add]
      gcongr
      linarith
    refine (Real.rpow_le_rpow (by positivity) h1 hp.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.exp_one_rpow]
  have hint : ENNReal.ofReal (∫ ζ, k ζ * (‖f (z + ζ)‖ * Real.exp (-ψ (z + ζ))) ^ p) ≤
      ENNReal.ofReal (Real.exp p) * I := by
    have h0 : ∀ ζ, 0 ≤ k ζ * (‖f (z + ζ)‖ * Real.exp (-ψ (z + ζ))) ^ p := fun ζ ↦
      mul_nonneg (hk.mem_Icc ζ).1 (Real.rpow_nonneg (by positivity) _)
    have h1 : ENNReal.ofReal (∫ ζ, k ζ * (‖f (z + ζ)‖ * Real.exp (-ψ (z + ζ))) ^ p) ≤
        ∫⁻ ζ, ENNReal.ofReal (k ζ * (‖f (z + ζ)‖ * Real.exp (-ψ (z + ζ))) ^ p) := by
      by_cases hi : Integrable fun ζ ↦ k ζ * (‖f (z + ζ)‖ * Real.exp (-ψ (z + ζ))) ^ p
      · exact (ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0)).le
      · simp [integral_undef hi]
    have htr : (∫⁻ ζ in ball (0 : Cn n) r,
        ENNReal.ofReal (‖f (z + ζ)‖ * Real.exp (-φ (z + ζ))) ^ p) = I := by
      have := (measurePreserving_add_left volume z).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.addLeft z).measurableEmbedding
        (fun w ↦ ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ^ p) (ball z r)
      rwa [preimage_add_ball, sub_self] at this
    refine h1.trans ?_
    rw [← htr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun ζ ↦ ?_
    by_cases hζ : ζ ∈ ball (0 : Cn n) r
    · rw [indicator_of_mem hζ, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _)
        (hk.mem_Icc ζ).2).trans (hcomp _ _ _ ?_)
      linarith [(abs_le.1 (hclose (z + ζ))).1]
    · have : k ζ = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hζ (hk.isTest.tsupport_subset h)
      simp [this]
  have hz : (‖f z‖ * Real.exp (-φ z)) ^ p ≤
      Real.exp p * (‖f z‖ * Real.exp (-ψ z)) ^ p :=
    hcomp _ _ _ (by linarith [(abs_le.1 (hclose z)).2])
  have hmain : (‖f z‖ * Real.exp (-φ z)) ^ p ≤ Real.exp p * Real.exp (p * M' * r ^ 2) /
      (∫ ζ, k ζ) * ∫ ζ, k ζ * (‖f (z + ζ)‖ * Real.exp (-ψ (z + ζ))) ^ p := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hK, mul_assoc (Real.exp p)]
    refine (mul_le_mul_of_nonneg_right hz hK.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsub (Real.exp_nonneg _)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
  refine (ENNReal.ofReal_le_ofReal hmain).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul_right hint _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  change _ = ENNReal.ofReal A
  congr 1
  rw [hA, two_mul, Real.exp_add]
  ring

/-- The real part of an entire function is `C²` as a function of the real variables. -/
theorem contDiff_re_of_differentiable {H : Cn n → ℂ} (hH : Differentiable ℂ H) :
    ContDiff ℝ 2 fun x ↦ (H x).re :=
  reCLM.contDiff.comp ((hH.contDiff_of_finiteDimensional (n := 2)).restrict_scalars ℝ)

/-- A function with bounded Levi form is bounded at a point by its `L¹` norm on the unit ball
around it: the sub-mean value inequality for `±q + M ‖· - z‖²`. -/
private theorem abs_mul_integral_cutoff_le {M : ℝ} (hM : 0 ≤ M) {k : Cn n → ℝ}
    (hk : IsCutoff (1 / 2) 1 k) {q : Cn n → ℝ} (hq : ContDiff ℝ 2 q)
    (hlevi : ∀ x v, |levi q x v| ≤ M * ‖v‖ ^ 2) (z : Cn n) :
    |q z| * (∫ ζ, k ζ) ≤ (∫ x in ball z 1, |q x|) + M * ∫ ζ, k ζ := by
  have hkey : ∀ s : ℝ, |s| = 1 → s * q z * (∫ ζ, k ζ) ≤
      (∫ x in ball z 1, |q x|) + M * ∫ ζ, k ζ := by
    intro s hs
    set u : Cn n → ℝ := fun x ↦ s * q x + M * ‖x - z‖ ^ 2 with hu
    have hsq : ContDiff ℝ 2 fun x ↦ s * q x := contDiff_const.mul hq
    have huc : ContDiff ℝ 2 u := hsq.add (contDiff_const.mul (contDiff_norm_sub_sq z))
    have hulevi : ∀ x v, 0 ≤ levi u x v := fun x v ↦ by
      rw [hu, levi_add_const_mul_norm_sub_sq hsq.contDiffAt, levi_const_mul s hq.contDiffAt]
      have h1 : |s * levi q x v| ≤ M * ‖v‖ ^ 2 := by
        rw [abs_mul, hs, one_mul]
        exact hlevi x v
      linarith [(abs_le.1 h1).1]
    have h := mul_integral_le_of_levi_nonneg hk.isCircledKernel (u := u) (z := z)
      huc.contDiffOn fun x _ v ↦ hulevi x v
    have huz : u z = s * q z := by simp [hu]
    rw [huz] at h
    refine h.trans ?_
    have hi1 : Integrable fun ζ ↦ k ζ * |q (z + ζ)| :=
      hk.isTest.integrable_mul_comp_add hq.continuous.abs z
    have hi2 : Integrable fun ζ ↦ M * k ζ := hk.isTest.integrable.const_mul _
    have h2 : (∫ ζ, k ζ * u (z + ζ)) ≤ ∫ ζ, (k ζ * |q (z + ζ)| + M * k ζ) := by
      refine integral_mono (hk.isTest.integrable_mul_comp_add huc.continuous z) (hi1.add hi2)
        fun ζ ↦ ?_
      by_cases hζ : ζ ∈ tsupport k
      · have hζ1 : ‖ζ‖ ≤ 1 := (mem_ball_zero_iff.1 (hk.isTest.tsupport_subset hζ)).le
        have h3 : s * q (z + ζ) ≤ |q (z + ζ)| := by
          refine (le_abs_self _).trans_eq ?_
          rw [abs_mul, hs, one_mul]
        have h4 : M * ‖ζ‖ ^ 2 ≤ M :=
          mul_le_of_le_one_right hM (pow_le_one₀ (norm_nonneg _) hζ1)
        simp only [hu, add_sub_cancel_left]
        rw [mul_comm M (k ζ), ← mul_add]
        exact mul_le_mul_of_nonneg_left (add_le_add h3 h4) (hk.mem_Icc ζ).1
      · simp [image_eq_zero_of_notMem_tsupport hζ]
    refine h2.trans ?_
    rw [integral_add hi1 hi2, integral_const_mul]
    refine add_le_add ?_ le_rfl
    have htr : (∫ x in ball z 1, |q x|) = ∫ ζ in ball (0 : Cn n) 1, |q (z + ζ)| := by
      have := (measurePreserving_add_left volume z).setIntegral_preimage_emb
        (MeasurableEquiv.addLeft z).measurableEmbedding (fun x ↦ |q x|) (ball z 1)
      rwa [preimage_add_ball, sub_self, eq_comm] at this
    have hiq : IntegrableOn (fun ζ ↦ |q (z + ζ)|) (ball (0 : Cn n) 1) :=
      ((hq.continuous.comp (continuous_const.add continuous_id)).abs.continuousOn
        |>.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    rw [htr, ← integral_indicator measurableSet_ball]
    refine integral_mono hi1 (hiq.integrable_indicator measurableSet_ball) fun ζ ↦ ?_
    by_cases hζ : ζ ∈ ball (0 : Cn n) 1
    · rw [indicator_of_mem hζ]
      exact mul_le_of_le_one_left (abs_nonneg _) (hk.mem_Icc ζ).2
    · have : k ζ = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hζ (hk.isTest.tsupport_subset h)
      simp [this, hζ]
  have h1 := hkey 1 abs_one
  have h2 := hkey (-1) (by rw [abs_neg, abs_one])
  rcases abs_cases (q z) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- Up to the real part of an entire function, a weight is bounded on each ball around `z₀` by a
constant that depends only on the radius and on the upper bound of `√-1 ∂∂̄φ`. -/
theorem exists_global_gauge (n : ℕ) (M : ℝ) :
    ∃ C : ℝ → ℝ, ∀ (m : ℝ) (φ : Cn n → ℝ), IsWeight m M φ → ∀ z₀ : Cn n,
      ∃ H : Cn n → ℂ, Differentiable ℂ H ∧
        ∀ R : ℝ, ∀ z ∈ ball (0 : Cn n) R, |φ (z₀ + z) - (H z).re| ≤ C R := by
  obtain ⟨k, hk⟩ := exists_isCutoff n (r₁ := 1 / 2) (r₂ := 1) (by norm_num) (by norm_num)
  have hK := hk.integral_pos (by norm_num : (0 : ℝ) < 1 / 2)
  set M' := max M 0
  have hM0 : 0 ≤ M' := le_max_right _ _
  set A : ℝ := ∫ z : Cn n, M' ^ 2 * (‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2))
  set V : ℝ := volume.real (ball (0 : Cn n) 1) with hV
  refine ⟨fun R ↦ (Real.exp ((R + 1) ^ 2) * A + V) / (∫ ζ, k ζ) + M' + 1,
    fun m φ hφ z₀ ↦ ?_⟩
  obtain ⟨ψ, hψ, -, hlevi, hclose⟩ := exists_smooth_weight hφ.max_zero one_pos
  set ψ' : Cn n → ℝ := fun y ↦ ψ (z₀ + y) with hψ'def
  have hψ' : ContDiff ℝ (⊤ : ℕ∞) ψ' := hψ.comp (contDiff_const.add contDiff_id)
  have hlevi' : ∀ z v, |levi ψ' z v| ≤ M' * ‖v‖ ^ 2 := fun z v ↦ by
    have h1 : levi ψ' z v = levi ψ (z - -z₀) v := by
      rw [← levi_comp_sub]
      simp only [hψ'def, sub_neg_eq_add, add_comm]
    have h2 := hlevi (z - -z₀) v
    rw [h1, abs_of_nonneg ((mul_nonneg hφ.pos.le (sq_nonneg _)).trans h2.1)]
    exact h2.2
  obtain ⟨H, a, hH, -, hrep, haint, haA⟩ := exists_entire_approx hM0 hψ' hlevi'
  refine ⟨H, hH, fun R z hz ↦ ?_⟩
  rw [mem_ball_zero_iff] at hz
  set q : Cn n → ℝ := fun x ↦ ψ' x - (H x).re with hq
  have hHan : ∀ x, AnalyticAt ℂ H x := fun x ↦
    hH.differentiableOn.analyticAt_of_finiteDimensional univ_mem
  have hReH := contDiff_re_of_differentiable hH
  have hqc : ContDiff ℝ 2 q := (hψ'.of_le (by norm_cast)).sub hReH
  have hqlevi : ∀ x v, levi q x v = levi ψ' x v := fun x v ↦ by
    have h1 := levi_add (z := x) hqc.contDiffAt hReH.contDiffAt v
    simp only [hq, sub_add_cancel, levi_re_eq_zero (hHan x), add_zero] at h1
    exact h1.symm
  have hqint : IntegrableOn (fun x ↦ |q x|) (ball z 1) :=
    (hqc.continuous.abs.continuousOn.integrableOn_compact (isCompact_closedBall z 1)).mono_set
      ball_subset_closedBall
  have hbound : (∫ x in ball z 1, |q x|) ≤ Real.exp ((R + 1) ^ 2) * A + V := by
    have hvol : volume.real (ball z 1) = V := by
      rw [hV, measureReal_def, measureReal_def, Measure.addHaar_ball_center]
    have h1 : (∫ x in ball z 1, |q x|) ≤ ∫ x in ball z 1,
        (Real.exp ((R + 1) ^ 2) * (‖a x‖ ^ 2 * Real.exp (-‖x‖ ^ 2)) + 1) := by
      have hi1 : IntegrableOn (fun x ↦ Real.exp ((R + 1) ^ 2) *
          (‖a x‖ ^ 2 * Real.exp (-‖x‖ ^ 2))) (ball z 1) := (haint.const_mul _).integrableOn
      have hi2 : IntegrableOn (fun _ : Cn n ↦ (1 : ℝ)) (ball z 1) :=
        integrableOn_const measure_ball_lt_top.ne
      refine setIntegral_mono_on hqint (hi1.add hi2) measurableSet_ball fun x hx ↦ ?_
      have hxR : ‖x‖ ≤ R + 1 := by
        have h2 := norm_le_norm_add_norm_sub' x z
        rw [mem_ball, dist_eq_norm] at hx
        linarith
      have h3 : |q x| ≤ ‖a x‖ ^ 2 + 1 := by
        rw [hq]
        simp only [hrep x]
        rw [abs_mul, abs_two]
        nlinarith [Complex.abs_re_le_norm (a x), sq_nonneg (‖a x‖ - 1)]
      refine h3.trans (add_le_add ?_ le_rfl)
      rw [mul_left_comm, ← Real.exp_add]
      refine le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp ?_)
      nlinarith [norm_nonneg x]
    have hi1 : IntegrableOn (fun x ↦ Real.exp ((R + 1) ^ 2) *
        (‖a x‖ ^ 2 * Real.exp (-‖x‖ ^ 2))) (ball z 1) := (haint.const_mul _).integrableOn
    rw [integral_add hi1 (integrableOn_const measure_ball_lt_top.ne), integral_const_mul,
      setIntegral_const, smul_eq_mul, mul_one, hvol] at h1
    refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)) le_rfl)
    exact (setIntegral_le_integral haint (.of_forall fun x ↦ by positivity)).trans haA
  have hqz : |q z| ≤ (Real.exp ((R + 1) ^ 2) * A + V) / (∫ ζ, k ζ) + M' := by
    have h3 := abs_mul_integral_cutoff_le hM0 hk hqc (fun x v ↦ (hqlevi x v).symm ▸ hlevi' x v) z
    rw [div_add' _ _ _ hK.ne', le_div_iff₀ hK]
    exact h3.trans (add_le_add hbound le_rfl)
  have h4 : |φ (z₀ + z) - ψ' z| ≤ 1 := by
    rw [abs_sub_comm]
    exact hclose _
  calc |φ (z₀ + z) - (H z).re| = |q z + (φ (z₀ + z) - ψ' z)| := by
        congr 1
        simp only [hq]
        ring
    _ ≤ |q z| + |φ (z₀ + z) - ψ' z| := abs_add_le _ _
    _ ≤ _ := add_le_add hqz h4

/-- Subtracting the real part of an entire function does not change the bounds of a weight. -/
theorem _root_.FH.IsWeight.sub_re {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ)
    {H : Cn n → ℂ} (hH : Differentiable ℂ H) : IsWeight m M fun x ↦ φ x - (H x).re := by
  have hHan : ∀ x, AnalyticAt ℂ H x := fun x ↦
    hH.differentiableOn.analyticAt_of_finiteDimensional univ_mem
  have hReH := contDiff_re_of_differentiable hH
  have key : ∀ χ : Cn n → ℝ, IsTest univ χ → ∀ v : Cn n,
      ∫ z, (φ z - (H z).re) * levi χ z v = ∫ z, φ z * levi χ z v := fun χ hχ v ↦ by
    have h0 : ∫ z, (H z).re * levi χ z v = 0 := by
      rw [integral_mul_levi isOpen_univ hReH.contDiffOn hχ v]
      simp [levi_re_eq_zero (hHan _)]
    simp only [sub_mul]
    rw [integral_sub (integrable_mul_levi hφ.continuous.locallyIntegrable hχ v)
      (integrable_mul_levi hReH.continuous.locallyIntegrable hχ v), h0, sub_zero]
  exact ⟨hφ.continuous.sub hReH.continuous, hφ.pos,
    fun χ hχ h0 v ↦ (hφ.le_integral χ hχ h0 v).trans_eq (key χ hχ v).symm,
    fun χ hχ h0 v ↦ (key χ hχ v).trans_le (hφ.integral_le χ hχ h0 v)⟩

/-- The average `avg k u` as an integral against the translated kernel. -/
theorem avg_eq_integral_sub (k u : Cn n → ℝ) (z : Cn n) : avg k u z = ∫ x, u x * k (x - z) := by
  rw [avg, ← integral_sub_right_eq_self (fun ζ ↦ k ζ * u (z + ζ)) z]
  congr 1 with x
  rw [add_sub_cancel, mul_comm]

/-- A weight minus a pluriharmonic function has, where it is bounded, a modulus of continuity that
depends only on the bounds. -/
theorem exists_modulus (n : ℕ) (M C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℝ) (φ : Cn n → ℝ), IsWeight m M φ → ∀ H : Cn n → ℂ,
      Differentiable ℂ H → ∀ z₀ : Cn n, (∀ z ∈ ball z₀ 2, |φ z - (H z).re| ≤ C) →
        ∀ z ∈ ball z₀ 1, ∀ w ∈ ball z₀ 1, dist z w ≤ δ →
          |(φ z - (H z).re) - (φ w - (H w).re)| ≤ ε := by
  set M' := max M 0
  have hM0 : 0 ≤ M' := le_max_right _ _
  obtain ⟨r, hr, hr2, hrε⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ M' * r ^ 2 ≤ ε / 4 := by
    have h1 : (0 : ℝ) < ε / (4 * (M' + 1)) := by positivity
    refine ⟨min (1 / 2) √(ε / (4 * (M' + 1))), lt_min (by norm_num) (Real.sqrt_pos.2 h1),
      min_le_left _ _, ?_⟩
    have h2 : min (1 / 2) √(ε / (4 * (M' + 1))) ^ 2 ≤ ε / (4 * (M' + 1)) := by
      refine (pow_le_pow_left₀ (le_min (by norm_num) (Real.sqrt_nonneg _))
        (min_le_right _ _) 2).trans_eq (Real.sq_sqrt h1.le)
    refine (mul_le_mul_of_nonneg_left h2 hM0).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨k, hk⟩ := exists_isCutoff n (half_pos hr) (half_lt_self hr)
  have hK := hk.integral_pos (half_pos hr)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hk.isTest.hasCompactSupport
    hk.isTest.contDiff (by simp)
  set V : ℝ := volume.real (ball (0 : Cn n) r) with hV
  set D : ℝ := |C| * L * (2 * V) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨ε / 2 * (∫ ζ, k ζ) / (D + 1), by positivity, fun m φ hφ H hH z₀ hC z hz w hw hzw ↦ ?_⟩
  set u : Cn n → ℝ := fun x ↦ φ x - (H x).re
  have huw : IsWeight m M' u := (hφ.sub_re hH).max_zero
  have huc := huw.continuous
  have happ : ∀ x, |(∫ ζ, k ζ)⁻¹ * avg k u x - u x| ≤ ε / 4 := fun x ↦
    abs_inv_mul_sub_le hK ((huw.abs_avg_sub_le hM0 hk x).trans
      (mul_le_mul_of_nonneg_right hrε hK.le))
  have hint : ∀ x, Integrable fun y ↦ u y * k (y - x) := fun x ↦
    (huc.mul (hk.isTest.contDiff.continuous.comp (continuous_id.sub continuous_const)))
      |>.integrable_of_hasCompactSupport
        (hk.isTest.hasCompactSupport.comp_homeomorph (Homeomorph.subRight x)).mul_left
  have hsupp : ∀ x y : Cn n, k (y - x) ≠ 0 → y ∈ ball x r := fun x y h ↦ by
    rw [mem_ball, dist_eq_norm]
    exact hk.norm_lt_of_ne_zero h
  have hdiff : |avg k u z - avg k u w| ≤ D * dist z w := by
    have h1 : avg k u z - avg k u w = ∫ y, (u y * k (y - z) - u y * k (y - w)) := by
      rw [avg_eq_integral_sub, avg_eq_integral_sub]
      exact (integral_sub (hint z) (hint w)).symm
    rw [h1, ← Real.norm_eq_abs]
    have hsub : ∀ x ∈ ball z₀ 1, ball x r ⊆ ball z₀ 2 := fun x hx ↦
      ball_subset_ball' (by rw [mem_ball] at hx; linarith)
    have h2 : ∀ y, ‖u y * k (y - z) - u y * k (y - w)‖ ≤
        (ball z r ∪ ball w r).indicator (fun _ ↦ |C| * (L * dist z w)) y := by
      intro y
      by_cases hy : y ∈ ball z r ∪ ball w r
      · rw [indicator_of_mem hy, ← mul_sub, norm_mul]
        have hy2 : y ∈ ball z₀ 2 := hy.elim (fun h ↦ hsub z hz h) fun h ↦ hsub w hw h
        refine mul_le_mul ((hC y hy2).trans (le_abs_self C)) ?_ (norm_nonneg _) (abs_nonneg _)
        rw [← dist_eq_norm, ← dist_sub_left y z w]
        exact hL.dist_le_mul _ _
      · have hz0 : k (y - z) = 0 := by_contra fun h ↦ hy (.inl (hsupp z y h))
        have hw0 : k (y - w) = 0 := by_contra fun h ↦ hy (.inr (hsupp w y h))
        simp [hy, hz0, hw0]
    have hfin : volume (ball z r ∪ ball w r) ≠ ⊤ :=
      (measure_union_lt_top measure_ball_lt_top measure_ball_lt_top).ne
    have hms : MeasurableSet (ball z r ∪ ball w r) := measurableSet_ball.union measurableSet_ball
    refine (norm_integral_le_of_norm_le ((integrableOn_const hfin).integrable_indicator hms)
      (.of_forall h2)).trans ?_
    rw [integral_indicator_const _ hms, smul_eq_mul]
    have hvol : volume.real (ball z r ∪ ball w r) ≤ 2 * V := by
      refine (measureReal_union_le _ _).trans_eq ?_
      rw [two_mul, hV]
      simp only [measureReal_def, Measure.addHaar_ball_center]
    refine (mul_le_mul_of_nonneg_right hvol (by positivity)).trans_eq ?_
    rw [hD]
    ring
  have hmid : |(∫ ζ, k ζ)⁻¹ * avg k u z - (∫ ζ, k ζ)⁻¹ * avg k u w| ≤ ε / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hK), inv_mul_le_iff₀ hK]
    refine hdiff.trans ((mul_le_mul_of_nonneg_left hzw hD0).trans ?_)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have : 0 ≤ ε / 2 * ∫ ζ, k ζ := by positivity
    nlinarith
  change |u z - u w| ≤ ε
  have h1 := abs_le.1 (happ z)
  have h2 := abs_le.1 (happ w)
  have h3 := abs_le.1 hmid
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The gauge of `exists_global_gauge` centred at the point itself. -/
private theorem exists_gauge_ball {φ : Cn n → ℝ} {C : ℝ → ℝ}
    {z₀ : Cn n} (h : ∃ H : Cn n → ℂ, Differentiable ℂ H ∧
      ∀ R : ℝ, ∀ z ∈ ball (0 : Cn n) R, |φ (z₀ + z) - (H z).re| ≤ C R) (R : ℝ) :
    ∃ H : Cn n → ℂ, Differentiable ℂ H ∧ ∀ x ∈ ball z₀ R, |φ x - (H x).re| ≤ C R := by
  obtain ⟨H, hH, hb⟩ := h
  refine ⟨fun x ↦ H (x - z₀), hH.comp (differentiable_id.sub_const z₀), fun x hx ↦ ?_⟩
  have := hb R (x - z₀) (by rwa [mem_ball_zero_iff, ← dist_eq_norm])
  rwa [add_sub_cancel] at this

/-- Cauchy's estimate: a bounded holomorphic function is Lipschitz on a smaller ball. -/
theorem norm_sub_le_of_bound_ball {g : Cn n → ℂ} (hg : Differentiable ℂ g) {c : Cn n} {B : ℝ}
    (hB : ∀ y ∈ ball c (1 / 2), ‖g y‖ ≤ B) {y w : Cn n} (hy : y ∈ ball c (1 / 4))
    (hw : w ∈ ball c (1 / 4)) : ‖g y - g w‖ ≤ 8 * B * ‖y - w‖ := by
  refine (convex_ball c (1 / 4)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
    (fun x _ ↦ hg x) (fun x hx ↦ ?_) hw hy
  have h := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le (c := x) (r := 1 / 4) (M := B)
    hg.differentiableOn (by norm_num) fun a ha ↦ hB a
      (ball_subset_ball' (by rw [mem_ball] at hx; linarith) ha)
  linarith

/-- Equicontinuity of `|f| e^{-φ}`. It takes the place of the gradient estimate (15). -/
theorem exists_abs_sub_le (n : ℕ) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℝ) (φ : Cn n → ℝ), IsWeight m M φ → ∀ f : Cn n → ℂ,
      Differentiable ℂ f → ∀ z w : Cn n, dist z w ≤ δ →
        ENNReal.ofReal |‖f z‖ * Real.exp (-φ z) - ‖f w‖ * Real.exp (-φ w)| ≤
          ENNReal.ofReal ε * ∫⁻ x in ball z 1, ENNReal.ofReal (‖f x‖ * Real.exp (-φ x)) := by
  obtain ⟨Cg, hCg⟩ := exists_global_gauge n M
  set C₂ := Cg 2
  obtain ⟨C₁, hC₁⟩ := exists_submean n M (r := 1 / 2) (p := 1) (by norm_num) one_pos
  set E := Real.exp C₂
  have hE0 : 0 < E := Real.exp_pos _
  set η : ℝ := min 1 (ε / (4 * ((C₁ : ℝ) * E * E) + 1)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨δ₁, hδ₁, hmod⟩ := exists_modulus n M C₂ hη0
  set δ₂ : ℝ := ε / (16 * ((C₁ : ℝ) * E * E) + 1) with hδ₂
  have hδ₂0 : 0 < δ₂ := by positivity
  refine ⟨min (min δ₁ δ₂) (1 / 8), lt_min (lt_min hδ₁ hδ₂0) (by norm_num),
    fun m φ hφ f hf z w hzw ↦ ?_⟩
  have hzw1 : dist z w ≤ δ₁ := hzw.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hzw2 : dist z w ≤ δ₂ := hzw.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hzw8 : dist z w ≤ 1 / 8 := hzw.trans (min_le_right _ _)
  obtain ⟨H, hH, hgauge⟩ := exists_gauge_ball (hCg m φ hφ z) 2
  set u : Cn n → ℝ := fun x ↦ φ x - (H x).re with hu
  set g : Cn n → ℂ := fun x ↦ f x * Complex.exp (-H x) with hg
  have hgd : Differentiable ℂ g := hf.mul hH.neg.cexp
  have hrel : ∀ x, ‖f x‖ * Real.exp (-φ x) = ‖g x‖ * Real.exp (-u x) := fun x ↦ by
    rw [hg, hu]
    simp only [norm_mul, Complex.norm_exp, neg_re]
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have hcont : Continuous fun x ↦ ‖f x‖ * Real.exp (-φ x) :=
    hf.continuous.norm.mul (Real.continuous_exp.comp hφ.continuous.neg)
  set S : ℝ := ∫ x in ball z 1, ‖f x‖ * Real.exp (-φ x)
  have hS0 : 0 ≤ S := integral_nonneg fun x ↦ by positivity
  have hSeq : (∫⁻ x in ball z 1, ENNReal.ofReal (‖f x‖ * Real.exp (-φ x))) =
      ENNReal.ofReal S :=
    (ofReal_integral_eq_lintegral_ofReal ((hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall z 1)).mono_set ball_subset_closedBall)
      (.of_forall fun x ↦ by positivity)).symm
  have hgb : ∀ x ∈ ball z (1 / 2), ‖g x‖ ≤ (C₁ : ℝ) * S * E := by
    intro x hx
    have h1 := hC₁ m φ hφ f x hf.differentiableOn
    simp only [ENNReal.rpow_one] at h1
    have h2 : ball x (1 / 2) ⊆ ball z 1 :=
      ball_subset_ball' (by rw [mem_ball] at hx; linarith)
    have h3 := h1.trans (mul_le_mul_right (lintegral_mono_set h2) _)
    rw [hSeq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C₁.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity), hrel] at h3
    have hux : u x ≤ C₂ := (le_abs_self _).trans
      (hgauge x (ball_subset_ball' (by rw [mem_ball] at hx; linarith) (mem_ball_self one_half_pos)))
    have h4 : ‖g x‖ = ‖g x‖ * Real.exp (-u x) * Real.exp (u x) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [h4]
    exact mul_le_mul h3 (Real.exp_le_exp.2 hux) (Real.exp_nonneg _) (by positivity)
  have hz4 : z ∈ ball z (1 / 4) := mem_ball_self (by norm_num)
  have hw4 : w ∈ ball z (1 / 4) := by
    rw [mem_ball, dist_comm]
    linarith
  have hlip := norm_sub_le_of_bound_ball hgd hgb hz4 hw4
  rw [← dist_eq_norm z w] at hlip
  have huz : |u z| ≤ C₂ := hgauge z (mem_ball_self two_pos)
  have huzw : |u z - u w| ≤ η :=
    hmod m φ hφ H hH z hgauge z (mem_ball_self one_pos) w
      (ball_subset_ball (by norm_num) hw4) hzw1
  have hexp : |Real.exp (-u z) - Real.exp (-u w)| ≤ E * (2 * η) := by
    have h1 : Real.exp (-u z) - Real.exp (-u w) =
        -(Real.exp (-u z) * (Real.exp (u z - u w) - 1)) := by
      rw [mul_sub, ← Real.exp_add, neg_add_eq_sub,
        show u z - u w - u z = -u w by ring]
      ring
    have h2 : |u z - u w| ≤ 1 := huzw.trans (min_le_left _ _)
    rw [h1, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.2 ((neg_le_abs _).trans huz))
      ((Real.abs_exp_sub_one_le h2).trans (by linarith)) (abs_nonneg _) hE0.le
  have hmain : |‖f z‖ * Real.exp (-φ z) - ‖f w‖ * Real.exp (-φ w)| ≤ ε * S := by
    rw [hrel, hrel]
    have h1 : ‖g z‖ * Real.exp (-u z) - ‖g w‖ * Real.exp (-u w) =
        (‖g z‖ - ‖g w‖) * Real.exp (-u z) +
          ‖g w‖ * (Real.exp (-u z) - Real.exp (-u w)) := by ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-u z)), abs_norm]
    have h2 : |‖g z‖ - ‖g w‖| * Real.exp (-u z) ≤ 8 * ((C₁ : ℝ) * S * E) * δ₂ * E :=
      mul_le_mul ((abs_norm_sub_norm_le _ _).trans (hlip.trans
        (mul_le_mul_of_nonneg_left hzw2 (by positivity))))
        (Real.exp_le_exp.2 ((neg_le_abs _).trans huz)) (Real.exp_nonneg _) (by positivity)
    have h3 : ‖g w‖ * |Real.exp (-u z) - Real.exp (-u w)| ≤ (C₁ : ℝ) * S * E * (E * (2 * η)) :=
      mul_le_mul (hgb w (ball_subset_ball (by norm_num) hw4)) hexp (abs_nonneg _)
        (by positivity)
    refine (add_le_add h2 h3).trans ?_
    set P : ℝ := (C₁ : ℝ) * E * E with hP
    have hP0 : 0 ≤ P := by positivity
    have h4 : P * δ₂ ≤ ε / 16 := by
      rw [hδ₂, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h5 : P * η ≤ ε / 4 := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hP0).trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc 8 * ((C₁ : ℝ) * S * E) * δ₂ * E + (C₁ : ℝ) * S * E * (E * (2 * η))
        = S * (8 * (P * δ₂) + 2 * (P * η)) := by rw [hP]; ring
      _ ≤ S * ε := mul_le_mul_of_nonneg_left (by linarith) hS0
      _ = ε * S := mul_comm _ _
  rw [hSeq, ← ENNReal.ofReal_mul hε.le]
  exact ENNReal.ofReal_le_ofReal hmain

/-- Near a zero, `|f| e^{-φ}` is at most a constant times the distance to the zero. -/
theorem exists_le_mul_dist (n : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℝ) (φ : Cn n → ℝ), IsWeight m M φ → ∀ f : Cn n → ℂ,
      Differentiable ℂ f → ∀ S : ℝ, (∀ z, ‖f z‖ * Real.exp (-φ z) ≤ S) → ∀ z w : Cn n,
        f w = 0 → ‖f z‖ * Real.exp (-φ z) ≤ C * dist z w * S := by
  obtain ⟨Cg, hCg⟩ := exists_global_gauge n M
  set C₂ := Cg 2
  set E := Real.exp C₂
  have hE0 : 0 < E := Real.exp_pos _
  refine ⟨8 * (E * E) + 8, by positivity, fun m φ hφ f hf S hS z w hfw ↦ ?_⟩
  have hS0 : 0 ≤ S := le_trans (by positivity) (hS z)
  have hd := dist_nonneg (x := z) (y := w)
  by_cases hzw : 1 / 8 ≤ dist z w
  · refine (hS z).trans (le_mul_of_one_le_left hS0 ?_)
    nlinarith [mul_pos hE0 hE0]
  rw [not_le] at hzw
  obtain ⟨H, hH, hgauge⟩ := exists_gauge_ball (hCg m φ hφ w) 2
  set u : Cn n → ℝ := fun x ↦ φ x - (H x).re with hu
  set g : Cn n → ℂ := fun x ↦ f x * Complex.exp (-H x) with hg
  have hgd : Differentiable ℂ g := hf.mul hH.neg.cexp
  have hrel : ∀ x, ‖f x‖ * Real.exp (-φ x) = ‖g x‖ * Real.exp (-u x) := fun x ↦ by
    rw [hg, hu]
    simp only [norm_mul, Complex.norm_exp, neg_re]
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have hgb : ∀ x ∈ ball w (1 / 2), ‖g x‖ ≤ S * E := by
    intro x hx
    have hux : u x ≤ C₂ := (le_abs_self _).trans
      (hgauge x (ball_subset_ball (by norm_num) hx))
    have h4 : ‖g x‖ = ‖g x‖ * Real.exp (-u x) * Real.exp (u x) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [h4, ← hrel]
    exact mul_le_mul (hS x) (Real.exp_le_exp.2 hux) (Real.exp_nonneg _) hS0
  have hw4 : w ∈ ball w (1 / 4) := mem_ball_self (by norm_num)
  have hz4 : z ∈ ball w (1 / 4) := by
    rw [mem_ball]
    linarith
  have hlip := norm_sub_le_of_bound_ball hgd hgb hz4 hw4
  have hgw : g w = 0 := by simp [hg, hfw]
  rw [hgw, sub_zero, ← dist_eq_norm] at hlip
  have huz : |u z| ≤ C₂ := hgauge z (ball_subset_ball (by norm_num) hz4)
  rw [hrel]
  refine (mul_le_mul hlip (Real.exp_le_exp.2 ((neg_le_abs _).trans huz)) (Real.exp_nonneg _)
    (by positivity)).trans ?_
  have : 0 ≤ dist z w * S := mul_nonneg hd hS0
  calc 8 * (S * E) * dist z w * E = 8 * (E * E) * (dist z w * S) := by ring
    _ ≤ (8 * (E * E) + 8) * (dist z w * S) := by
        exact mul_le_mul_of_nonneg_right (by linarith) this
    _ = (8 * (E * E) + 8) * dist z w * S := by ring

/-- The weighted function `f e^{-φ}` is continuous. -/
theorem continuous_mul_exp_neg {φ : Cn n → ℝ} (hφ : Continuous φ) {f : Cn n → ℂ}
    (hf : Continuous f) : Continuous fun z ↦ f z * (Real.exp (-φ z) : ℂ) :=
  hf.mul (continuous_ofReal.comp hφ.neg.rexp)

/-- The norm of a complex number times a real exponential. -/
theorem norm_mul_ofReal_exp (a : ℂ) (x : ℝ) : ‖a * (Real.exp x : ℂ)‖ = ‖a‖ * Real.exp x := by
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _)]

/-- The norm of `A^p_φ` is the `L^p` norm of `f e^{-φ}`, also for `p = ∞`. -/
theorem fockNorm_eq_eLpNorm {φ : Cn n → ℝ} (hφ : Continuous φ) {f : Cn n → ℂ} (hf : Continuous f)
    (p : ℝ≥0∞) :
    fockNorm φ p f = eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume := by
  have hg := continuous_mul_exp_neg hφ hf
  have hw : Continuous fun z ↦ ‖f z‖ * Real.exp (-φ z) :=
    hf.norm.mul (Real.continuous_exp.comp hφ.neg)
  have henorm : ∀ z, ‖f z * (Real.exp (-φ z) : ℂ)‖ₑ =
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) := fun z ↦ by
    rw [← ofReal_norm, norm_mul_ofReal_exp]
  unfold fockNorm
  split_ifs with hp
  · rw [hp, eLpNorm_exponent_top hg.aestronglyMeasurable, eLpNormEssSup]
    simp only [henorm]
    refine le_antisymm (iSup_le fun z ↦ ?_) (essSup_le_of_ae_le _ (.of_forall fun z ↦
      le_iSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) z))
    by_contra! hlt
    have hopen : IsOpen {x | essSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) volume <
        ENNReal.ofReal (‖f x‖ * Real.exp (-φ x))} :=
      isOpen_lt continuous_const (ENNReal.continuous_ofReal.comp hw)
    refine (hopen.measure_pos volume ⟨z, hlt⟩).ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [ENNReal.ae_le_essSup fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))]
      with x hx
    exact not_lt.2 hx
  · exact eLpNorm_congr_norm_ae hw.aestronglyMeasurable hg.aestronglyMeasurable
      (.of_forall fun z ↦ by rw [norm_mul_ofReal_exp, Real.norm_of_nonneg (by positivity)])

/-- `seqNorm` is the `lpNorm` of the weighted data. -/
theorem seqNorm_eq_lpNorm (φ : Cn n → ℝ) (p : ℝ≥0∞) (Λ : Set (Cn n)) (a : Cn n → ℂ) :
    seqNorm φ p Λ a = lpNorm p fun x : Λ ↦ a x * (Real.exp (-φ x) : ℂ) := by
  have henorm : ∀ x, ‖a x * (Real.exp (-φ x) : ℂ)‖ₑ =
      ENNReal.ofReal (‖a x‖ * Real.exp (-φ x)) := fun x ↦ by
    rw [← ofReal_norm, norm_mul_ofReal_exp]
  unfold seqNorm lpNorm
  simp only [henorm]
  split_ifs
  · exact (iSup_subtype'' Λ fun x ↦ ENNReal.ofReal (‖a x‖ * Real.exp (-φ x))).symm
  · rfl

/-- A set with boundedly many points in every unit ball is countable. -/
theorem countable_of_encard_inter_ball_le {Λ : Set (Cn n)} {N : ℕ}
    (hN : ∀ x, (Λ ∩ ball x 1).encard ≤ N) : Λ.Countable := by
  have hfin : ∀ k : ℕ, (Λ ∩ closedBall (0 : Cn n) k).Finite := fun k ↦ by
    obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact
      (isCompact_closedBall (0 : Cn n) k) one_pos
    refine (ht.biUnion fun x _ ↦
      finite_of_encard_le_coe (hN x)).subset fun a ha ↦ ?_
    obtain ⟨x, hx, hax⟩ := mem_iUnion₂.1 (hcov ha.2)
    exact mem_iUnion₂.2 ⟨x, hx, ha.1, hax⟩
  refine (countable_iUnion fun k ↦ (hfin k).countable).mono fun a ha ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_ge ‖a‖
  exact mem_iUnion.2 ⟨k, ha, mem_closedBall_zero_iff.2 hk⟩

/-- **Corollary 3.2**: the local Bessel bound. -/
theorem exists_bessel (n : ℕ) (M : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ (m : ℝ) (φ : Cn n → ℝ), IsWeight m M φ → ∀ (Λ : Set (Cn n)) (N : ℕ),
      (∀ x, (Λ ∩ ball x 1).encard ≤ N) → ∀ f : Cn n → ℂ, DifferentiableOn ℂ f (thickening 1 Λ) →
        (∑' a : Λ, ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ^ p) ^ (1 / p) ≤
          C * N * (∫⁻ w in thickening 1 Λ,
            ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  obtain ⟨C, hC⟩ := exists_submean n M (r := 1) (p := p) one_pos hp0
  refine ⟨C ^ (1 / p), fun m φ hφ Λ N hN f hf ↦ ?_⟩
  set g : Cn n → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ^ p
  set T := thickening 1 Λ
  have hcount : Countable Λ := (countable_of_encard_inter_ball_le hN).to_subtype
  have hgm : AEMeasurable g (volume.restrict T) := by
    have h1 : ContinuousOn (fun w ↦ ‖f w‖ * Real.exp (-φ w)) T :=
      hf.continuousOn.norm.mul (Real.continuous_exp.comp hφ.continuous.neg).continuousOn
    exact ((h1.aemeasurable isOpen_thickening.measurableSet).ennreal_ofReal).pow_const p
  have hsub : ∀ a : Λ, ball (a : Cn n) 1 ⊆ T := fun a x hx ↦
    mem_thickening_iff.2 ⟨a, a.property, hx⟩
  have h1 : ∀ a : Λ, g a ≤ C * ∫⁻ w in T, (ball (a : Cn n) 1).indicator g w := fun a ↦ by
    rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.2 (hsub a)]
    exact hC m φ hφ f a (hf.mono (hsub a))
  have hpt : ∀ w, ∑' a : Λ, (ball (a : Cn n) 1).indicator g w ≤ N * g w := fun w ↦ by
    set s : Set Λ := {a | dist w a < 1}
    have h2 : ∑' a : Λ, (ball (a : Cn n) 1).indicator g w = ∑' _ : s, g w := by
      rw [tsum_subtype s fun _ ↦ g w]
      refine tsum_congr fun a ↦ ?_
      by_cases hx : dist w a < 1
      · rw [indicator_of_mem (mem_ball.2 hx), indicator_of_mem (show a ∈ s from hx)]
      · rw [indicator_of_notMem (mt mem_ball.1 hx), indicator_of_notMem (show a ∉ s from hx)]
    have h3 : s.encard ≤ N := by
      refine le_trans ?_ (hN w)
      rw [← Subtype.val_injective.encard_image]
      refine encard_le_encard ?_
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a.property, by rw [mem_ball, dist_comm]; exact ha⟩
    rw [h2, ENNReal.tsum_set_const]
    exact mul_le_mul_left (by exact_mod_cast h3) _
  have h4 : ∑' a : Λ, g a ≤ C * N * ∫⁻ w in T, g w := by
    refine (tsum_le_tsum h1).trans ?_
    rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun a : Λ ↦ hgm.indicator measurableSet_ball,
      mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N)]
    exact mul_le_mul_right (lintegral_mono fun w ↦ hpt w) _
  have h5 : (N : ℝ≥0∞) ^ (1 / p) ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h, hp0]
    · refine (ENNReal.rpow_le_rpow_of_exponent_le (by exact_mod_cast h) ?_).trans_eq
        (ENNReal.rpow_one _)
      rw [div_le_one hp0]
      exact hp
  have hq : 0 ≤ 1 / p := by positivity
  refine (ENNReal.rpow_le_rpow h4 hq).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.mul_rpow_of_nonneg _ _ hq,
    ENNReal.coe_rpow_of_nonneg _ hq]
  exact mul_le_mul_left (mul_le_mul_right h5 _) _

/-- The norm of `ℓ^p` of Mathlib is `lpNorm`. -/
theorem lpNorm_eq_enorm {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] (b : lp (fun _ : ι ↦ ℂ) p) :
    lpNorm p (fun i ↦ b i) = ‖b‖ₑ := by
  have hp : p ≠ 0 := (one_pos.trans_le Fact.out).ne'
  unfold lpNorm
  split_ifs with h
  · subst h
    refine le_antisymm (iSup_le fun i ↦ ?_) ?_
    · rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (lp.norm_apply_le_norm hp b i)
    rcases eq_or_ne (⨆ i, ‖b i‖ₑ) ⊤ with h | h
    · rw [h]
      exact le_top
    rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal h]
    refine lp.norm_le_of_forall_le ENNReal.toReal_nonneg fun i ↦ ?_
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono h (le_iSup (fun i ↦ ‖b i‖ₑ) i)
  · have hq : 0 < p.toReal := ENNReal.toReal_pos hp h
    have h1 : ∑' i, ‖b i‖ₑ ^ p.toReal = ‖b‖ₑ ^ p.toReal := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
        lp.norm_rpow_eq_tsum hq, ENNReal.ofReal_tsum_of_nonneg
          (fun i ↦ Real.rpow_nonneg (norm_nonneg _) _) ((lp.memℓp b).summable hq)]
      exact tsum_congr fun i ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
    rw [h1, one_div, ENNReal.rpow_rpow_inv hq.ne']

/-- A family with finite `lpNorm` belongs to `ℓ^p` of Mathlib. -/
theorem memℓp_of_lpNorm_lt_top {ι : Type*} {p : ℝ≥0∞} (hp : p ≠ 0) {c : ι → ℂ}
    (h : lpNorm p c < ∞) : Memℓp c p := by
  unfold lpNorm at h
  split_ifs at h with htop
  · subst htop
    refine memℓp_infty ⟨(⨆ i, ‖c i‖ₑ).toReal, ?_⟩
    rintro _ ⟨i, rfl⟩
    change ‖c i‖ ≤ _
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono h.ne (le_iSup (fun i ↦ ‖c i‖ₑ) i)
  · have hq : 0 < p.toReal := ENNReal.toReal_pos hp htop
    refine memℓp_gen ?_
    have h1 : ∑' i, ‖c i‖ₑ ^ p.toReal ≠ ⊤ := fun h2 ↦ by
      rw [h2, ENNReal.top_rpow_of_pos (by positivity)] at h
      exact lt_irrefl _ h
    refine (ENNReal.summable_toReal h1).congr fun i ↦ ?_
    rw [← ENNReal.toReal_rpow, toReal_eNorm]

/-- `seqNorm` as the norm of the weighted data in `ℓ^p(Λ)`. -/
theorem seqNorm_eq_enorm (φ : Cn n → ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (Λ : Set (Cn n))
    (a : Cn n → ℂ) (b : lp (fun _ : Λ ↦ ℂ) p)
    (hb : ∀ x : Λ, b x = a x * (Real.exp (-φ x) : ℂ)) : seqNorm φ p Λ a = ‖b‖ₑ := by
  rw [seqNorm_eq_lpNorm, ← lpNorm_eq_enorm b]
  exact congrArg _ (funext fun x ↦ (hb x).symm)

/-- The values of `|f| e^{-φ}` are controlled by the norm of `f` in `A^p_φ`. -/
theorem exists_le_fockNorm (n : ℕ) (M : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ (m : ℝ) (φ : Cn n → ℝ), IsWeight m M φ → ∀ f : Cn n → ℂ,
      Differentiable ℂ f → ∀ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
        C * fockNorm φ p f := by
  rcases eq_or_ne p ⊤ with htop | htop
  · refine ⟨1, fun m φ _ f _ z ↦ ?_⟩
    rw [ENNReal.coe_one, one_mul, fockNorm, ite_eq_left htop]
    exact le_iSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) z
  have hp0 : p ≠ 0 := (one_pos.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 htop
  obtain ⟨C, hC⟩ := exists_submean n M (r := 1) (p := p.toReal) one_pos hq
  refine ⟨C ^ p.toReal⁻¹, fun m φ hφ f hf z ↦ ?_⟩
  have hw : Continuous fun z ↦ ‖f z‖ * Real.exp (-φ z) :=
    hf.continuous.norm.mul (Real.continuous_exp.comp hφ.continuous.neg)
  have h1 : fockNorm φ p f = (∫⁻ w, ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ^ p.toReal)
      ^ p.toReal⁻¹ := by
    rw [fockNorm, ite_eq_right htop, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 htop
      hw.aestronglyMeasurable, one_div]
    congr 1
    refine lintegral_congr fun w ↦ ?_
    rw [Real.eNorm_of_nonneg (by positivity)]
  have h2 := (hC m φ hφ f z hf.differentiableOn).trans
    (mul_le_mul_right (setLIntegral_le_lintegral _ _) (C : ℝ≥0∞))
  have h3 := ENNReal.rpow_le_rpow h2 (inv_nonneg.2 hq.le)
  rwa [ENNReal.rpow_rpow_inv hq.ne', ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq.le),
    ← h1, ← ENNReal.coe_rpow_of_nonneg _ (inv_nonneg.2 hq.le)] at h3

/-- The data that can be interpolated with norm at most `k` form a closed set of `ℓ^p(Λ)`, by
Montel's theorem. -/
private theorem isClosed_setOf_interpolable {φ : Cn n → ℝ} (hφ : Continuous φ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp0 : p ≠ 0) {C₀ : ℝ≥0}
    (hC₀ : ∀ f : Cn n → ℂ, Differentiable ℂ f → ∀ z,
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ C₀ * fockNorm φ p f) (Λ : Set (Cn n)) (k : ℕ) :
    IsClosed {b : lp (fun _ : Λ ↦ ℂ) p | ∃ f, MemFock φ p f ∧ fockNorm φ p f ≤ k ∧
      ∀ x : Λ, f x = b x * (Real.exp (φ x) : ℂ)} := by
  refine IsSeqClosed.isClosed fun b b₀ hb hlim ↦ ?_
  choose f hf hfk hfv using hb
  have hbdd : TauCeti.IsLocallyBoundedOn f univ := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K _ hK
    obtain ⟨A, hA⟩ := hK.bddAbove_image hφ.continuousOn
    refine ⟨C₀ * k * Real.exp A, fun j z hz ↦ ?_⟩
    have h1 : ENNReal.ofReal (‖f j z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal (C₀ * k) := by
      rw [ENNReal.ofReal_mul C₀.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
      exact (hC₀ _ (hf j).1 z).trans (mul_le_mul_right (hfk j) _)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have h2 : ‖f j z‖ = ‖f j z‖ * Real.exp (-φ z) * Real.exp (φ z) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [h2]
    exact mul_le_mul h1 (Real.exp_le_exp.2 (hA (mem_image_of_mem φ hz))) (Real.exp_nonneg _)
      (by positivity)
  obtain ⟨σ, G, hσ, hG, hGlim⟩ := TauCeti.montel isOpen_univ
    (fun j ↦ (hf j).1.differentiableOn) hbdd
  have hGd : Differentiable ℂ G := differentiableOn_univ.1 hG
  have hpt : ∀ z, Tendsto (fun j ↦ f (σ j) z) atTop (𝓝 (G z)) := fun z ↦
    hGlim.tendsto_at (mem_univ z)
  have hGk : fockNorm φ p G ≤ k := by
    have hm : ∀ F : Cn n → ℂ, Continuous F →
        AEStronglyMeasurable (fun z ↦ F z * (Real.exp (-φ z) : ℂ)) volume := fun F hF ↦
      (hF.mul (continuous_ofReal.comp
        (Real.continuous_exp.comp hφ.neg))).aestronglyMeasurable
    rw [fockNorm_eq_eLpNorm hφ hGd.continuous]
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun j ↦ hm _ (hf (σ j)).1.continuous) _
      (hm _ hGd.continuous) (.of_forall fun z ↦ (hpt z).mul_const _)).trans ?_
    refine liminf_le_of_frequently_le' (.of_forall fun j ↦ ?_)
    rw [← fockNorm_eq_eLpNorm hφ (hf (σ j)).1.continuous]
    exact hfk _
  refine ⟨G, ⟨hGd, hGk.trans_lt (ENNReal.natCast_lt_top k)⟩, hGk, fun x ↦ ?_⟩
  have hcoord : Tendsto (fun j ↦ b (σ j) x) atTop (𝓝 (b₀ x)) := by
    have h1 := hlim.comp hσ.tendsto_atTop
    rw [tendsto_iff_norm_sub_tendsto_zero] at h1 ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) h1
    exact lp.norm_apply_le_norm hp0 (b (σ j) - b₀) x
  refine tendsto_nhds_unique (hpt x) ?_
  simp only [hfv]
  exact hcoord.mul_const _

/-- The constant of interpolation: the interpolating function can be chosen with a norm controlled
by the norm of the data (p. 2 of the paper). -/
theorem exists_interpolation_constant {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {Λ : Set (Cn n)} (h : IsInterpolatingSeq φ p Λ) :
    ∃ C : ℝ≥0, ∀ a : Cn n → ℂ, seqNorm φ p Λ a < ∞ →
      ∃ f, MemFock φ p f ∧ fockNorm φ p f ≤ C * seqNorm φ p Λ a ∧ ∀ x ∈ Λ, f x = a x := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hp0 : p ≠ 0 := (one_pos.trans_le hp).ne'
  obtain ⟨C₀, hC₀⟩ := exists_le_fockNorm n M hp
  set Y : ℕ → Set (lp (fun _ : Λ ↦ ℂ) p) := fun k ↦ {b | ∃ f, MemFock φ p f ∧ fockNorm φ p f ≤ k ∧
    ∀ x : Λ, f x = b x * (Real.exp (φ x) : ℂ)}
  have hcover : ⋃ k, Y k = univ := by
    refine eq_univ_of_forall fun b ↦ ?_
    classical
    set a : Cn n → ℂ := fun x ↦
      if hx : x ∈ Λ then b ⟨x, hx⟩ * (Real.exp (φ x) : ℂ) else 0 with ha
    have hseq : seqNorm φ p Λ a < ∞ := by
      rw [seqNorm_eq_enorm φ Λ a b fun x ↦ ?_]
      · exact eNorm_lt_top
      simp only [ha, x.property, ↓reduceDIte, Subtype.coe_eta]
      rw [mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one,
        mul_one]
    obtain ⟨f, hf, hfa⟩ := h a hseq
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hf.2.ne
    refine mem_iUnion.2 ⟨k, f, hf, hk.le, fun x ↦ ?_⟩
    rw [hfa x x.property]
    simp [ha]
  have hclosed : ∀ k : ℕ, IsClosed (Y k) := fun k ↦
    isClosed_setOf_interpolable hφ.continuous hp0 (C₀ := C₀) (hC₀ m φ hφ) Λ k
  obtain ⟨k, b₀, hb₀⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hb₀)
  refine ⟨(4 * k / r).toNNReal, fun a ha ↦ ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : lp (fun _ : Λ ↦ ℂ) p, ∀ x : Λ, b x = a x * (Real.exp (-φ x) : ℂ) := by
    refine ⟨⟨fun x : Λ ↦ a x * (Real.exp (-φ x) : ℂ), memℓp_of_lpNorm_lt_top hp0 ?_⟩,
      fun _ ↦ rfl⟩
    rwa [← seqNorm_eq_lpNorm]
  rw [seqNorm_eq_enorm φ Λ a b hb]
  have hab : ∀ x : Λ, b x * (Real.exp (φ x) : ℂ) = a x := fun x ↦ by
    rw [hb, mul_assoc, ← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one,
      mul_one]
  rcases eq_or_ne b 0 with hb0 | hb0
  · refine ⟨0, ⟨differentiable_const 0, ?_⟩, ?_, fun x hx ↦ ?_⟩
    · rw [fockNorm_eq_eLpNorm hφ.continuous continuous_zero]
      simp
    · rw [fockNorm_eq_eLpNorm hφ.continuous continuous_zero]
      simp
    · rw [← hab ⟨x, hx⟩, hb0]
      simp
  have hnb : 0 < ‖b‖ := norm_pos_iff.2 hb0
  set t : ℝ := r / (2 * ‖b‖) with ht
  have ht0 : 0 < t := by positivity
  have hmem : b₀ + (t : ℂ) • b ∈ Y k := by
    refine hball ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_of_nonneg ht0.le, ht,
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨f₁, hf₁, hk₁, hv₁⟩ := hmem
  obtain ⟨f₂, hf₂, hk₂, hv₂⟩ := hball (mem_ball_self hr)
  set f : Cn n → ℂ := ((t : ℂ)⁻¹) • (f₁ - f₂) with hf
  have hfd : Differentiable ℂ f := (hf₁.1.sub hf₂.1).const_smul _
  have hfn : fockNorm φ p f ≤ ENNReal.ofReal (4 * k / r) * ‖b‖ₑ := by
    have h1 : (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) = ((t : ℂ)⁻¹) •
        ((fun z ↦ f₁ z * (Real.exp (-φ z) : ℂ)) - fun z ↦ f₂ z * (Real.exp (-φ z) : ℂ)) := by
      ext z
      simp only [hf, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [fockNorm_eq_eLpNorm hφ.continuous hfd.continuous, h1, eLpNorm_const_smul]
    have h2 : ‖(t : ℂ)⁻¹‖ₑ = ENNReal.ofReal t⁻¹ := by
      rw [← ofReal_norm, norm_inv, Complex.norm_of_nonneg ht0.le]
    have h3 : ENNReal.ofReal (4 * k / r) * ‖b‖ₑ = ENNReal.ofReal t⁻¹ * (k + k) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_add (by positivity)
        (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ht]
      congr 1
      field_simp
      ring
    rw [h2, h3]
    refine mul_le_mul_right ((eLpNorm_sub_le hp).trans (add_le_add ?_ ?_)) _
    · rwa [← fockNorm_eq_eLpNorm hφ.continuous hf₁.1.continuous]
    · rwa [← fockNorm_eq_eLpNorm hφ.continuous hf₂.1.continuous]
  refine ⟨f, ⟨hfd, hfn.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)⟩,
    hfn, fun x hx ↦ ?_⟩
  have h1 := hv₁ ⟨x, hx⟩
  have h2 := hv₂ ⟨x, hx⟩
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
  rw [hf]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, h1, h2]
  rw [← hab ⟨x, hx⟩]
  field_simp
  ring

/-- **Corollary 3.3**: interpolating sets are separated. -/
theorem isSeparated_of_isInterpolatingSeq {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set (Cn n)} (h : IsInterpolatingSeq φ p Λ) :
    IsSeparated Λ := by
  have hp0 : p ≠ 0 := (one_pos.trans_le hp).ne'
  obtain ⟨C, hC⟩ := exists_interpolation_constant hφ hp h
  obtain ⟨C₀, hC₀⟩ := exists_le_fockNorm n M hp
  obtain ⟨C₁, hC₁, hdist⟩ := exists_le_mul_dist n M
  set S : ℝ := C₀ * C + 1
  have hS0 : 0 < S := by positivity
  refine ⟨(C₁ * S)⁻¹, inv_pos.2 (mul_pos hC₁ hS0), fun a ha b hb hab ↦ ?_⟩
  classical
  have : Fact (1 ≤ p) := ⟨hp⟩
  set d : Cn n → ℂ := fun x ↦ if x = a then (Real.exp (φ a) : ℂ) else 0 with hd
  set e : lp (fun _ : Λ ↦ ℂ) p := lp.single p ⟨a, ha⟩ 1 with he
  have hseq : seqNorm φ p Λ d = 1 := by
    rw [seqNorm_eq_enorm φ Λ d e fun x ↦ ?_]
    · rw [← ofReal_norm, he, lp.norm_single (pos_iff_ne_zero.2 hp0), norm_one,
        ENNReal.ofReal_one]
    rw [he, lp.single_apply]
    rcases eq_or_ne x ⟨a, ha⟩ with rfl | hx
    · simp only [Pi.single_eq_same, hd, ↓reduceIte]
      rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
    · have : (x : Cn n) ≠ a := fun h ↦ hx (Subtype.ext h)
      simp [hx, hd, this]
  obtain ⟨f, hf, hfn, hfd⟩ := hC d (by rw [hseq]; exact ENNReal.one_lt_top)
  rw [hseq, mul_one] at hfn
  have hbound : ∀ z, ‖f z‖ * Real.exp (-φ z) ≤ S := fun z ↦ by
    have h1 := (hC₀ m φ hφ f hf.1 z).trans (mul_le_mul_right hfn _)
    rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _), NNReal.coe_mul] at h1
    linarith
  have hfb : f b = 0 := by
    rw [hfd b hb]
    simp [hd, hab.symm]
  have h1 := hdist m φ hφ f hf.1 S hbound a b hfb
  have h2 : ‖f a‖ * Real.exp (-φ a) = 1 := by
    rw [hfd a ha]
    simp only [hd, ↓reduceIte]
    rw [Complex.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h2] at h1
  rw [inv_eq_one_div, div_le_iff₀ (mul_pos hC₁ hS0)]
  linarith

end SD
