/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.Compactness

/-!
# The weight of the counterexample to the printed Theorem 1.4

The weight is `φ(z) = ‖z‖² + F(Re z)` on `ℂ`, where `F'' = 12 h` and `h : ℝ → [0, 1]` vanishes on
the strips `4^k ≤ x ≤ 4^(k+1)`, `k` even, and is `1` on `4^k + 1 ≤ x ≤ 4^(k+1) - 1`, `k` odd. So
`Δφ` alternates between the values of the weights `‖z‖²` and `4‖z‖²` on wider and wider strips. The
file proves the estimates of the Bergman mass of the balls contained in these strips.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD.Counterexample

open FH SD

/-! ## The profile -/

/-- The union of the open strips `4^k < x < 4^(k+1)` with `k` odd. -/
def oddStrips : Set ℝ := ⋃ (k : ℕ) (_ : Odd k), Ioo (4 ^ k) (4 ^ (k + 1))

/-- The density `h` of the profile: the distance to the complement of `oddStrips`, cut at `1`. -/
def bump (x : ℝ) : ℝ := min 1 (infDist x oddStripsᶜ)

/-- The derivative of the profile. -/
def profileDeriv (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, 12 * bump s

/-- The profile `F`, with `F'' = 12 h`. -/
def profile (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, profileDeriv t

/-- The density `h` is continuous. -/
lemma continuous_bump : Continuous bump := continuous_const.min (continuous_infDist_pt _)

/-- The density `h` takes values in `[0, 1]`. -/
lemma bump_mem (x : ℝ) : bump x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one infDist_nonneg, min_le_left _ _⟩

/-- `h = 0` on the strips of even index. -/
lemma bump_eq_zero {k : ℕ} (hk : Even k) {x : ℝ} (hx : x ∈ Icc ((4 : ℝ) ^ k) (4 ^ (k + 1))) :
    bump x = 0 := by
  have h : x ∈ oddStripsᶜ := by
    simp only [oddStrips, mem_compl_iff, mem_iUnion, not_exists]
    intro m hm hxm
    have h1 : m < k + 1 :=
      (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 4)).1 (hxm.1.trans_le hx.2)
    have h2 : k < m + 1 :=
      (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 4)).1 (hx.1.trans_lt hxm.2)
    obtain rfl : m = k := by lia
    exact Nat.not_even_iff_odd.2 hm hk
  rw [bump, infDist_zero_of_mem h, min_eq_right zero_le_one]

/-- `h = 1` on the strips of odd index, away from their ends. -/
lemma bump_eq_one {k : ℕ} (hk : Odd k) {x : ℝ}
    (hx : x ∈ Icc ((4 : ℝ) ^ k + 1) (4 ^ (k + 1) - 1)) : bump x = 1 := by
  have h0 : (0 : ℝ) ∈ oddStripsᶜ := by
    simp only [oddStrips, mem_compl_iff, mem_iUnion, not_exists]
    intro m _ hm
    exact (pow_pos (by norm_num : (0 : ℝ) < 4) m).not_gt hm.1
  refine min_eq_left ((le_infDist ⟨0, h0⟩).2 fun y hy ↦ ?_)
  by_contra hlt
  rw [not_le, Real.dist_eq, abs_lt] at hlt
  refine hy (mem_iUnion₂.2 ⟨k, hk, ?_, ?_⟩)
  · linarith [hx.1]
  · linarith [hx.2]

/-- `F'' = 12 h`. -/
lemma hasDerivAt_profileDeriv (x : ℝ) : HasDerivAt profileDeriv (12 * bump x) x :=
  ((continuous_const.mul continuous_bump).integral_hasStrictDerivAt 0 x).hasDerivAt

/-- `F'` is continuous. -/
lemma continuous_profileDeriv : Continuous profileDeriv :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_profileDeriv x).continuousAt

/-- `profileDeriv` is the derivative of `F`. -/
lemma hasDerivAt_profile (x : ℝ) : HasDerivAt profile (profileDeriv x) x :=
  (continuous_profileDeriv.integral_hasStrictDerivAt 0 x).hasDerivAt

/-- `F'` is `C¹`. -/
lemma contDiff_profileDeriv : ContDiff ℝ 1 profileDeriv := by
  refine contDiff_one_iff_deriv.2 ⟨fun x ↦ (hasDerivAt_profileDeriv x).differentiableAt, ?_⟩
  rw [funext fun x ↦ (hasDerivAt_profileDeriv x).deriv]
  exact continuous_const.mul continuous_bump

/-- `F` is `C²`. -/
lemma contDiff_profile : ContDiff ℝ 2 profile := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_profile x).differentiableAt, by simp, ?_⟩
  rw [funext fun x ↦ (hasDerivAt_profile x).deriv]
  exact contDiff_profileDeriv

/-- On an interval where `h` is constant the profile is a quadratic polynomial. -/
lemma profile_add {s x₀ D t : ℝ} (h : ∀ x ∈ Icc (x₀ - D) (x₀ + D), bump x = s) (ht : |t| ≤ D) :
    profile (x₀ + t) = profile x₀ + profileDeriv x₀ * t + 6 * s * t ^ 2 := by
  have hsub : uIcc x₀ (x₀ + t) ⊆ Icc (x₀ - D) (x₀ + D) := by
    have hD : 0 ≤ D := (abs_nonneg t).trans ht
    rw [abs_le] at ht
    exact uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have h12 : Continuous fun y ↦ 12 * bump y := continuous_const.mul continuous_bump
  have hd : ∀ u ∈ uIcc x₀ (x₀ + t), profileDeriv u = profileDeriv x₀ + 12 * s * (u - x₀) := by
    intro u hu
    have hi : ∫ y in x₀..u, 12 * bump y = ∫ _ in x₀..u, 12 * s :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [h y (hsub (uIcc_subset_uIcc_left hu hy))]
    have hadd := intervalIntegral.integral_interval_sub_left
      (h12.intervalIntegrable (μ := volume) 0 u) (h12.intervalIntegrable (μ := volume) 0 x₀)
    rw [hi, intervalIntegral.integral_const, smul_eq_mul] at hadd
    unfold profileDeriv
    linear_combination hadd
  have hP := intervalIntegral.integral_interval_sub_left
    (continuous_profileDeriv.intervalIntegrable (μ := volume) 0 (x₀ + t))
    (continuous_profileDeriv.intervalIntegrable (μ := volume) 0 x₀)
  have hQ : ∫ u in x₀..(x₀ + t), (profileDeriv x₀ + 12 * s * (u - x₀)) =
      profileDeriv x₀ * t + 6 * s * t ^ 2 := by
    have hder (u : ℝ) : HasDerivAt (fun u ↦ profileDeriv x₀ * u + 6 * s * (u - x₀) ^ 2)
        (profileDeriv x₀ + 12 * s * (u - x₀)) u := by
      have := ((hasDerivAt_id u).const_mul (profileDeriv x₀)).add
        ((((hasDerivAt_id u).sub_const x₀).pow 2).const_mul (6 * s))
      refine this.congr_deriv ?_
      simp only [id_eq]
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hder u)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  rw [intervalIntegral.integral_congr hd, hQ] at hP
  unfold profile
  linear_combination hP

/-! ## The weight -/

/-- The linear map `z ↦ Re z`. -/
def reCoord : Cn 1 →L[ℝ] ℝ :=
  reCLM.comp ((EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).restrictScalars ℝ)

/-- `reCoord` is the real part of the coordinate. -/
@[simp]
lemma reCoord_apply (z : Cn 1) : reCoord z = (z 0).re := rfl

/-- The weight of the counterexample. -/
def weight (z : Cn 1) : ℝ := ‖z‖ ^ 2 + profile (z 0).re

/-- The norm on `ℂ¹` is the modulus of the coordinate. -/
lemma norm_sq_one (v : Cn 1) : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]

/-- The real part of the coordinate is bounded by the norm. -/
lemma abs_re_le_norm (v : Cn 1) : |(v 0).re| ≤ ‖v‖ :=
  (Complex.abs_re_le_norm _).trans (PiLp.norm_apply_le v 0)

/-- The second derivative of a function of `Re z`. -/
lemma fderiv_fderiv_comp_reCoord (z v w : Cn 1) :
    fderiv ℝ (fderiv ℝ fun x ↦ profile (reCoord x)) z v w =
      12 * bump (reCoord z) * reCoord v * reCoord w := by
  have h1 : fderiv ℝ (fun x ↦ profile (reCoord x)) =
      fun x ↦ profileDeriv (reCoord x) • reCoord :=
    funext fun x ↦
      ((hasDerivAt_profile (reCoord x)).comp_hasFDerivAt x reCoord.hasFDerivAt).fderiv
  have h2 := ((hasDerivAt_profileDeriv (reCoord z)).comp_hasFDerivAt z
    reCoord.hasFDerivAt).smul_const reCoord
  rw [h1, show (fun x ↦ profileDeriv (reCoord x) • reCoord) =
    fun y ↦ (profileDeriv ∘ reCoord) y • reCoord from rfl, h2.fderiv]
  simp

/-- The Levi form of the weight is `1 + 3 h`. -/
lemma levi_weight (z v : Cn 1) :
    levi weight z v = (1 + 3 * bump (z 0).re) * ‖v‖ ^ 2 := by
  have hF : ContDiff ℝ 2 fun x ↦ profile (reCoord x) := contDiff_profile.comp reCoord.contDiff
  have hw : weight = fun x ↦ profile (reCoord x) + 1 * ‖x - 0‖ ^ 2 := by
    funext x
    simp [weight, add_comm]
  rw [hw, levi_add_const_mul_norm_sub_sq hF.contDiffAt, levi, fderiv_fderiv_comp_reCoord,
    fderiv_fderiv_comp_reCoord, norm_sq_one, Complex.sq_norm, Complex.normSq_apply]
  have hI : reCoord (I • v) = -(v 0).im := by simp
  rw [hI, reCoord_apply, reCoord_apply]
  ring

/-- The weight has curvature between `1` and `4`. -/
lemma isWeight_weight : IsWeight 1 4 weight := by
  refine isWeight_of_levi_mem one_pos ?_ fun z v ↦ ?_
  · exact ((contDiff_id.norm_sq ℂ).add (contDiff_profile.comp reCoord.contDiff))
  · have h := bump_mem (z 0).re
    rw [levi_weight]
    exact ⟨mul_le_mul_of_nonneg_right (by linarith [h.1]) (sq_nonneg _),
      mul_le_mul_of_nonneg_right (by linarith [h.2]) (sq_nonneg _)⟩

/-- On a strip where `h = s` the weight is `(1 + 3 s) ‖z‖²` up to a pluriharmonic function. -/
lemma exists_weight_add {s D : ℝ} (w : Cn 1)
    (h : ∀ x ∈ Icc ((w 0).re - D) ((w 0).re + D), bump x = s) :
    ∃ H : Cn 1 → ℂ, Differentiable ℂ H ∧ ∀ z : Cn 1, |(z 0).re| ≤ D →
      weight (w + z) = (1 + 3 * s) * ‖z‖ ^ 2 + (H z).re := by
  refine ⟨fun z ↦ ((‖w 0‖ ^ 2 + profile (w 0).re : ℝ) : ℂ) + 2 * conj (w 0) * z 0 +
    (profileDeriv (w 0).re : ℂ) * z 0 + ((3 * s : ℝ) : ℂ) * z 0 ^ 2, ?_, fun z hz ↦ ?_⟩
  · have h0 : Differentiable ℂ fun z : Cn 1 ↦ z 0 :=
      (EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).differentiable
    fun_prop
  · have hp := profile_add h hz
    simp only [weight, norm_sq_one, PiLp.add_apply, add_re]
    rw [hp]
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp only [pow_two, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
      conj_re, conj_im, re_ofNat, im_ofNat]
    ring

/-! ## The kernels of the weights `‖z‖²` and `4 ‖z‖²` -/

/-- The weight `c ‖z‖²`. -/
def gauss (c : ℝ) (z : Cn 1) : ℝ := c * ‖z‖ ^ 2

/-- `c ‖z‖²` with `c ∈ [1, 4]` is a weight with the same bounds. -/
lemma isWeight_gauss {c : ℝ} (h1 : 1 ≤ c) (h4 : c ≤ 4) : IsWeight 1 4 (gauss c) := by
  refine isWeight_of_levi_mem one_pos (contDiff_const.mul (contDiff_id.norm_sq ℂ)) fun z v ↦ ?_
  have h : levi (gauss c) z v = c * ‖v‖ ^ 2 := by
    have h0 : gauss c = fun x : Cn 1 ↦ (fun _ ↦ (0 : ℝ)) x + c * ‖x - 0‖ ^ 2 := by
      funext x
      simp [gauss]
    rw [h0, levi_add_const_mul_norm_sub_sq contDiffAt_const]
    simp [levi]
  rw [h]
  exact ⟨mul_le_mul_of_nonneg_right h1 (sq_nonneg _), mul_le_mul_of_nonneg_right h4 (sq_nonneg _)⟩

/-- The diagonal value at the origin of the kernel of the weight `‖z‖²`. -/
def kappa : ℝ := (fockKernel (gauss 1) 0 0).re

/-- `κ > 0`. -/
lemma kappa_pos : 0 < kappa := by
  obtain ⟨c, C, hc, -, h⟩ := exists_kernel_bounds 1 one_pos 4
  have h0 := (h _ (isWeight_gauss le_rfl (by norm_num))).1 0
  have he : gauss 1 0 = 0 := by simp [gauss]
  rw [he] at h0
  simp only [mul_zero, Real.exp_zero, mul_one] at h0
  exact hc.trans_le h0

private lemma integral_eq_four_mul (g : Cn 1 → ℂ) :
    ∫ u, g u = 4 * ∫ z, g ((2 : ℂ) • z) := by
  have h2 (z : Cn 1) : (2 : ℂ) • z = (2 : ℝ) • z := by
    rw [← Complex.coe_smul, ofReal_ofNat]
  have hd : Module.finrank ℝ (Cn 1) = 2 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  simp only [h2]
  rw [Measure.integral_comp_smul volume g (2 : ℝ), hd, real_smul]
  norm_num
  ring

private lemma memFock_comp_smul {φ ψ : Cn 1 → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {c : ℝ} (hc : c ≠ 0) (h : ∀ z, ψ z = φ ((c : ℂ) • z)) {f : Cn 1 → ℂ}
    (hf : MemFock φ 2 f) : MemFock ψ 2 fun z ↦ f ((c : ℂ) • z) := by
  have hd : Differentiable ℂ fun z ↦ f ((c : ℂ) • z) :=
    hf.1.comp (differentiable_id.const_smul (c : ℂ))
  refine memFock_two_of_memLp hψ hd ?_
  have hL := memLp_two_of_memFock hφ hf
  have hc' : Continuous fun z ↦ f ((c : ℂ) • z) * (Real.exp (-ψ z) : ℂ) :=
    hd.continuous.mul (continuous_ofReal.comp (Real.continuous_exp.comp hψ.neg))
  rw [memLp_two_iff_integrable_sq_norm hc'.aestronglyMeasurable]
  have hi := (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).1 hL
  have he (z : Cn 1) : (c : ℂ) • z = c • z := Complex.coe_smul c z
  refine (hi.comp_smul hc).congr (.of_forall fun z ↦ ?_)
  simp only [he, h]

/-- The diagonal value at `0` for the weight `4 ‖z‖²` is `4 κ`. -/
lemma fockKernel_gauss_four : (fockKernel (gauss 4) 0 0).re = 4 * kappa := by
  have h1 := isWeight_gauss le_rfl (by norm_num : (1 : ℝ) ≤ 4)
  have h4 := isWeight_gauss (by norm_num : (1 : ℝ) ≤ 4) le_rfl
  have hK := isReproducingKernel_fockKernel h1
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hr2 : ((2 : ℝ) : ℂ) = 2 := ofReal_ofNat 2
  have hr2' : (((2 : ℝ)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by rw [ofReal_inv, hr2]
  have hg (z : Cn 1) : gauss 4 z = gauss 1 ((2 : ℂ) • z) := by
    simp only [gauss, norm_smul, RCLike.norm_ofNat]
    ring
  have h : IsReproducingKernel (gauss 4)
      (fun z w ↦ 4 * fockKernel (gauss 1) ((2 : ℂ) • z) ((2 : ℂ) • w)) := by
    refine ⟨fun w ↦ ?_, fun f hf w ↦ ?_⟩
    · have := memFock_comp_smul h1.continuous h4.continuous (two_ne_zero' ℝ)
        (by simpa only [hr2] using hg) (hK.memFock ((2 : ℂ) • w))
      simp only [hr2] at this
      refine memFock_two_of_memLp h4.continuous (this.1.const_mul 4) ?_
      refine ((memLp_two_of_memFock h4.continuous this).const_mul 4).ae_eq (.of_forall fun z ↦ ?_)
      exact (mul_assoc _ _ _).symm
    · have hf' : MemFock (gauss 1) 2 fun u ↦ f ((2 : ℂ)⁻¹ • u) := by
        have := memFock_comp_smul h4.continuous h1.continuous (inv_ne_zero (two_ne_zero' ℝ))
          (fun u ↦ by rw [hr2', hg, smul_inv_smul₀ h2]) hf
        simpa only [hr2'] using this
      have hr := hK.reproduces _ hf' ((2 : ℂ) • w)
      rw [inv_smul_smul₀ h2, integral_eq_four_mul, ← integral_const_mul] at hr
      refine hr.trans (integral_congr_ae (.of_forall fun z ↦ ?_))
      simp only [inv_smul_smul₀ h2, ← hg, map_mul, map_ofNat]
      ring
  rw [(isReproducingKernel_fockKernel h4).eq h4.continuous h]
  simp [kappa]

/-- The diagonal value at `0` for the weight `(1 + 3 s) ‖z‖²`, `s ∈ {0, 1}`. -/
lemma fockKernel_gauss {s : ℝ} (hs : s = 0 ∨ s = 1) :
    (fockKernel (gauss (1 + 3 * s)) 0 0).re = (1 + 3 * s) * kappa := by
  rcases hs with rfl | rfl
  · norm_num [kappa]
  · norm_num [fockKernel_gauss_four]

/-! ## The diagonal of the kernel on the strips -/

/-- Far inside the strips where `h = s` the diagonal is close to the one of `(1 + 3 s) ‖z‖²`. -/
lemma exists_abs_diagonal_sub_le {s : ℝ} (hs : s = 0 ∨ s = 1) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w : Cn 1, (∀ x ∈ Icc ((w 0).re - D) ((w 0).re + D), bump x = s) →
      |(fockKernel weight w w).re * Real.exp (-2 * weight w) - (1 + 3 * s) * kappa| ≤ η := by
  by_contra hcon
  push Not at hcon
  have hbad (j : ℕ) := hcon j j.cast_nonneg
  choose w hw hfar using hbad
  choose H hHd hH using fun j ↦ exists_weight_add (w j) (hw j)
  set φ : ℕ → Cn 1 → ℝ := fun j z ↦ weight (z - -w j) + (-H j z).re with hφdef
  have hHn (j : ℕ) : Differentiable ℂ fun z ↦ -H j z := (hHd j).neg
  have hφ (j : ℕ) : IsWeight 1 4 (φ j) := IsWeight_translate isWeight_weight (-w j) (hHn j)
  have hlim : TendstoLocallyUniformly φ (gauss (1 + 3 * s)) atTop := by
    refine Metric.tendstoLocallyUniformly_iff.2 fun ε hε x ↦ ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (‖x‖ + 1)]
      with j hj y hy
    have hy' : |(y 0).re| ≤ j := by
      have := norm_le_norm_add_norm_sub' y x
      rw [mem_ball, dist_eq_norm] at hy
      exact (abs_re_le_norm y).trans (by linarith)
    have : φ j y = gauss (1 + 3 * s) y := by
      simp only [hφdef, gauss, sub_neg_eq_add, add_comm y, hH j y hy', neg_re]
      ring
    rwa [this, dist_self]
  have ht : Tendsto (fun j ↦ fockKernel (φ j) 0 0) atTop
      (𝓝 (fockKernel (gauss (1 + 3 * s)) 0 0)) :=
    (tendstoLocallyUniformlyOn_univ.2 (tendsto_fockKernel hφ hlim)).tendsto_at
      (mem_univ ((0 : Cn 1), (0 : Cn 1)))
  have hval (j : ℕ) : (fockKernel (φ j) 0 0).re =
      (fockKernel weight (w j) (w j)).re * Real.exp (-2 * weight (w j)) := by
    have h0 : weight (w j) = (H j 0).re := by
      simpa using hH j 0 (by simp)
    simp only [hφdef]
    rw [fockKernel_translate isWeight_weight (-w j) (hHn j), zero_sub, neg_neg, mul_conj,
      re_ofReal_mul, normSq_eq_norm_sq, Complex.norm_exp, ← Real.exp_natCast_mul, neg_re, ← h0,
      mul_comm]
    push_cast
    ring_nf
  have ht' := (continuous_re.tendsto _).comp ht
  rw [fockKernel_gauss hs] at ht'
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.1 ht' η hη).exists
  rw [Function.comp_apply, hval, Real.dist_eq] at hj
  exact (hfar j).not_ge hj.le

/-- The Bergman mass of a ball that lies far inside a strip where `h = s`. -/
lemma exists_bergmanMass_strip {s : ℝ} (hs : s = 0 ∨ s = 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (z : Cn 1) (r : ℝ),
      (∀ x ∈ Icc ((z 0).re - (r + D)) ((z 0).re + (r + D)), bump x = s) →
        ENNReal.ofReal ((1 + 3 * s) * kappa - kappa / 8) * volume (ball z r) ≤
            bergmanMass weight z r ∧
          bergmanMass weight z r ≤
            ENNReal.ofReal ((1 + 3 * s) * kappa + kappa / 8) * volume (ball z r) := by
  obtain ⟨D, hD0, hD⟩ := exists_abs_diagonal_sub_le hs (η := kappa / 8)
    (by linarith [kappa_pos])
  refine ⟨D, hD0, fun z r h ↦ ?_⟩
  have hu : ∀ u ∈ ball z r,
      |(fockKernel weight u u).re * Real.exp (-2 * weight u) - (1 + 3 * s) * kappa| ≤
        kappa / 8 := by
    intro u hu
    refine hD u fun x hx ↦ h x ?_
    have h1 : |(u 0).re - (z 0).re| ≤ r := by
      rw [← sub_re]
      rw [mem_ball, dist_eq_norm] at hu
      exact (abs_re_le_norm (u - z)).trans hu.le
    rw [abs_le] at h1
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  unfold bergmanMass
  rw [← setLIntegral_const, ← setLIntegral_const]
  constructor
  · refine setLIntegral_mono' measurableSet_ball fun u h' ↦ ENNReal.ofReal_le_ofReal ?_
    linarith [(abs_le.1 (hu u h')).1]
  · refine setLIntegral_mono' measurableSet_ball fun u h' ↦ ENNReal.ofReal_le_ofReal ?_
    linarith [(abs_le.1 (hu u h')).2]

end SD.Counterexample
