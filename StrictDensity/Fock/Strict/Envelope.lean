/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.WeakLimits

/-!
# Auxiliary facts for the strict density inequalities

The spaces `A^∞_φ`, locally uniform convergence of weights, series of entire functions with
envelopes.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

variable {m M : ℝ} {φ : Cn n → ℝ} {Λ : Set (Cn n)}

/-! ## Auxiliary facts -/

/-- Locally uniform convergence is preserved by multiplication with convergent constants. -/
theorem tendstoLocallyUniformly_const_mul {F : ℕ → Cn n → ℝ} {ψ : Cn n → ℝ}
    (hψ : Continuous ψ) (h : TendstoLocallyUniformly F ψ atTop) {s : ℕ → ℝ} {s₀ : ℝ}
    (hs : Tendsto s atTop (𝓝 s₀)) :
    TendstoLocallyUniformly (fun j z ↦ s j * F j z) (fun z ↦ s₀ * ψ z) atTop := by
  have h1 : TendstoLocallyUniformly (fun j (_ : Cn n) ↦ s j) (fun _ ↦ s₀) atTop :=
    tendstoLocallyUniformlyOn_univ.1
      (hs.tendstoUniformlyOn_const univ).tendstoLocallyUniformlyOn
  exact h1.mul₀ h continuous_const hψ

/-- The weights `tφ`, `t ∈ [1/2, 2]`, have common bounds. -/
theorem isWeight_const_mul_of_mem (hφ : IsWeight m M φ) {t : ℝ}
    (ht : t ∈ Icc (1 / 2 : ℝ) 2) : IsWeight (m / 2) (2 * max M 0) fun z ↦ t * φ z := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  refine IsWeight_mono (IsWeight_const_mul hφ.max_zero ht0) (half_pos hφ.pos) ?_ ?_
  · have := mul_le_mul_of_nonneg_right ht.1 hφ.pos.le
    linarith
  · exact mul_le_mul_of_nonneg_right ht.2 (le_max_right _ _)

/-- A bounded entire function (with respect to the weight) that is not small at `a` is not small
near `a`, uniformly in the weight, the function and the point. -/
theorem exists_half_le_of_dist_le (n : ℕ) (M : ℝ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℝ) (φ : Cn n → ℝ), IsWeight m M φ → ∀ f : Cn n → ℂ,
      Differentiable ℂ f → (∀ z, ‖f z‖ * Real.exp (-φ z) ≤ C) → ∀ a q : Cn n, dist a q ≤ δ →
        c ≤ ‖f a‖ * Real.exp (-φ a) → c / 2 ≤ ‖f q‖ * Real.exp (-φ q) := by
  set V : ℝ := (volume (ball (0 : Cn n) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set η : ℝ := c / (2 * (C * V + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hmod⟩ := exists_abs_sub_le n M hη0
  refine ⟨δ, hδ, fun m φ hφ f hf hfC a q hdist ha ↦ ?_⟩
  have hint : ∫⁻ x in ball a 1, ENNReal.ofReal (‖f x‖ * Real.exp (-φ x)) ≤
      ENNReal.ofReal (C * V) := by
    refine (setLIntegral_mono measurable_const fun x _ ↦
      ENNReal.ofReal_le_ofReal (hfC x)).trans ?_
    rw [setLIntegral_const, Measure.addHaar_ball_center, ENNReal.ofReal_mul hC, hV,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have h1 := (hmod m φ hφ f hf a q hdist).trans (mul_le_mul' le_rfl hint)
  rw [← ENNReal.ofReal_mul hη0.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 : η * (C * V) ≤ c / 2 := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hC hV0, hc.le]
  linarith [(le_abs_self _).trans (h1.trans h2)]

/-! ## Series with envelopes, and normalization -/

/-- A series `∑ β_j f_j` of entire functions whose envelopes are centred at a relatively separated
family, with bounded coefficients, is entire and is controlled by the envelope. -/
theorem exists_tsum_envelope {J : Type*} {y : J → Cn n} {N : ℕ} (hy : IsRelSep N y)
    (hφ : Continuous φ) {β : J → ℂ} {B : ℝ≥0} (hβ : ∀ j, ‖β j‖ ≤ B) {f : J → Cn n → ℂ}
    (hf : ∀ j, Differentiable ℂ (f j)) {U : Cn n → ℝ≥0∞} (hU : amalgamNorm U < ∞)
    (h : ∀ j z, ENNReal.ofReal (‖f j z‖ * Real.exp (-φ z)) ≤ U (z - y j)) :
    (∀ z, Summable fun j ↦ β j * f j z) ∧ (Differentiable ℂ fun z ↦ ∑' j, β j * f j z) ∧
      ∀ z, ENNReal.ofReal (‖∑' j, β j * f j z‖ * Real.exp (-φ z)) ≤
        ∑' j, ‖β j‖ₑ * U (z - y j) := by
  have hfam : IsLocFamily N y U fun j z ↦ f j z * (Real.exp (-φ z) : ℂ) :=
    ⟨hy, hU, fun j z ↦ by
      rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact h j z⟩
  have key : ∀ z₀ : Cn n, ∃ u : J → ℝ, Summable u ∧
      ∀ j, ∀ z ∈ ball z₀ 1, ‖β j * f j z‖ ≤ u j := by
    intro z₀
    obtain ⟨μ, hμ, hμle⟩ := hfam.exists_majorant z₀
    obtain ⟨E, hE⟩ := (isCompact_closedBall z₀ 1).exists_bound_of_continuousOn
      (Real.continuous_exp.comp hφ).continuousOn
    refine ⟨fun j ↦ B * (μ j * E), (hμ.mul_right E).mul_left _, fun j z hz ↦ ?_⟩
    have h1 := hμle j z hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    have h2 : Real.exp (φ z) ≤ E := by
      have := hE z (ball_subset_closedBall hz)
      rwa [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le] at this
    have h3 : ‖f j z‖ = ‖f j z‖ * Real.exp (-φ z) * Real.exp (φ z) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [norm_mul, h3]
    exact mul_le_mul (hβ j) (mul_le_mul h1 h2 (Real.exp_pos _).le
      ((mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans h1))
      (by positivity) B.coe_nonneg
  have hsumm : ∀ z, Summable fun j ↦ β j * f j z := by
    intro z
    obtain ⟨u, hu, hle⟩ := key z
    exact Summable.of_norm_bounded hu fun j ↦ hle j z (mem_ball_self one_pos)
  refine ⟨hsumm, fun z₀ ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨u, hu, hle⟩ := key z₀
    have hT := (tendstoUniformlyOn_tsum hu hle).tendstoLocallyUniformlyOn
    have hd := hT.differentiableOn_of_locallyCompactSpace
      (Eventually.of_forall fun t ↦ (Differentiable.fun_sum fun j _ ↦
        (hf j).const_mul (β j)).differentiableOn) isOpen_ball
    exact hd.differentiableAt (ball_mem_nhds _ one_pos)
  · have h1 : ‖∑' j, β j * f j z‖ₑ ≤ ∑' j, ‖β j * f j z‖ₑ := eNorm_tsum_le_tsum_eNorm
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    refine (mul_le_mul' h1 le_rfl).trans ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun j ↦ ?_
    rw [eNorm_mul, mul_assoc, ← ofReal_norm (f j z),
      ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact mul_le_mul' le_rfl (h j z)

/-- Normalization of a function that does not vanish at `q`. -/
theorem exists_peak_of_le {f : Cn n → ℂ} (hf : Differentiable ℂ f) (h0 : ∀ a ∈ Λ, f a = 0)
    {q : Cn n} {κ : ℝ} (hκ : 0 < κ) (hq : κ ≤ ‖f q‖ * Real.exp (-φ q)) {V : Cn n → ℝ≥0∞}
    (h : ∀ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ V (z - q)) :
    ∃ g : Cn n → ℂ, Differentiable ℂ g ∧ (∀ a ∈ Λ, g a = 0) ∧
      g q * (Real.exp (-φ q) : ℂ) = 1 ∧
      ∀ z, ENNReal.ofReal (‖g z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal κ⁻¹ * V (z - q) := by
  set l : ℂ := f q * (Real.exp (-φ q) : ℂ) with hl
  have hln : ‖l‖ = ‖f q‖ * Real.exp (-φ q) := by
    rw [hl, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hκl : κ ≤ ‖l‖ := hln ▸ hq
  have hl0 : l ≠ 0 := norm_pos_iff.1 (hκ.trans_le hκl)
  refine ⟨fun z ↦ l⁻¹ * f z, hf.const_mul _, fun a ha ↦ by simp [h0 a ha], ?_, fun z ↦ ?_⟩
  · rw [mul_assoc, ← hl, inv_mul_cancel₀ hl0]
  · refine le_trans ?_ (mul_le_mul' le_rfl (h z))
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hκ.le), norm_mul, norm_inv, mul_assoc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact inv_anti₀ hκ hκl

end SD
