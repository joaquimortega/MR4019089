/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.WeakLimits
public import TauCeti.Analysis.Complex.UniformLimit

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

/-- A bounded entire function (with respect to the weight) belongs to `A^∞_φ`. -/
theorem memFock_top_of_bound {f : Cn n → ℂ} (hf : Differentiable ℂ f) (B : ℝ)
    (h : ∀ z, ‖f z‖ * Real.exp (-φ z) ≤ B) : MemFock φ ∞ f := by
  refine ⟨hf, lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := B))⟩
  rw [fockNorm, ite_eq_left rfl]
  exact iSup_le fun z ↦ ENNReal.ofReal_le_ofReal (h z)

/-- The functions of `A^∞_φ` are bounded with respect to the weight. -/
theorem exists_bound_of_memFock_top {f : Cn n → ℂ} (hf : MemFock φ ∞ f) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ z, ‖f z‖ * Real.exp (-φ z) ≤ S := by
  refine ⟨(fockNorm φ ∞ f).toReal, ENNReal.toReal_nonneg, fun z ↦ ?_⟩
  refine (ENNReal.ofReal_le_iff_le_toReal hf.2.ne).1 ?_
  rw [fockNorm, ite_eq_left rfl]
  exact le_iSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) z

/-- Locally uniform convergence passes to subsequences. -/
theorem tendstoLocallyUniformly_subseq {F : ℕ → Cn n → ℝ} {ψ : Cn n → ℝ}
    (h : TendstoLocallyUniformly F ψ atTop) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    TendstoLocallyUniformly (fun j ↦ F (σ j)) ψ atTop := by
  intro u hu x
  obtain ⟨t, ht, h'⟩ := h u hu x
  exact ⟨t, ht, hσ.tendsto_atTop.eventually h'⟩

/-- Locally uniform convergence is preserved by multiplication with convergent constants. -/
theorem tendstoLocallyUniformly_const_mul {F : ℕ → Cn n → ℝ} {ψ : Cn n → ℝ}
    (hψ : Continuous ψ) (h : TendstoLocallyUniformly F ψ atTop) {s : ℕ → ℝ} {s₀ : ℝ}
    (hs : Tendsto s atTop (𝓝 s₀)) :
    TendstoLocallyUniformly (fun j z ↦ s j * F j z) (fun z ↦ s₀ * ψ z) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at h ⊢
  intro K hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  have hF := h K hK
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
  intro ε hε
  set B' : ℝ := max B 0
  have h1 : (0 : ℝ) < |s₀| + 1 := by positivity
  have h2 : (0 : ℝ) < B' + 1 := by positivity
  filter_upwards [hF (ε / 2 / (|s₀| + 1)) (by positivity),
    Metric.tendsto_nhds.1 hs (min 1 (ε / 2 / (B' + 1))) (lt_min one_pos (by positivity))]
    with j hj hsj x hx
  rw [Real.dist_eq] at hsj ⊢
  have hsj1 : |s j - s₀| < 1 := hsj.trans_le (min_le_left _ _)
  have hsj2 : |s j - s₀| < ε / 2 / (B' + 1) := hsj.trans_le (min_le_right _ _)
  have hsj3 : |s j| ≤ |s₀| + 1 := by
    have := abs_sub_abs_le_abs_sub (s j) s₀
    linarith
  have hψx : |ψ x| ≤ B' := by
    rw [← Real.norm_eq_abs]
    exact (hB x hx).trans (le_max_left _ _)
  have hFx := hj x hx
  rw [Real.dist_eq] at hFx
  have e1 : |s j| * |ψ x - F j x| ≤ ε / 2 := by
    calc |s j| * |ψ x - F j x| ≤ (|s₀| + 1) * (ε / 2 / (|s₀| + 1)) :=
          mul_le_mul hsj3 hFx.le (abs_nonneg _) h1.le
      _ = ε / 2 := by field_simp
  have e2 : |s j - s₀| * |ψ x| < ε / 2 := by
    calc |s j - s₀| * |ψ x| ≤ |s j - s₀| * (B' + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < ε / 2 / (B' + 1) * (B' + 1) := mul_lt_mul_of_pos_right hsj2 h2
      _ = ε / 2 := by field_simp
  calc |s₀ * ψ x - s j * F j x| = |s j * (ψ x - F j x) - (s j - s₀) * ψ x| := by ring_nf
    _ ≤ |s j * (ψ x - F j x)| + |(s j - s₀) * ψ x| := abs_sub _ _
    _ < ε := by rw [abs_mul, abs_mul]; linarith

/-- The weights `tφ`, `t ∈ [1/2, 2]`, have common bounds. -/
theorem isWeight_const_mul_of_mem (hφ : IsWeight m M φ) {t : ℝ}
    (ht : t ∈ Icc (1 / 2 : ℝ) 2) : IsWeight (m / 2) (2 * max M 0) fun z ↦ t * φ z := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  refine IsWeight_mono (IsWeight_const_mul hφ.max_zero ht0) (half_pos hφ.pos) ?_ ?_
  · have := mul_le_mul_of_nonneg_right ht.1 hφ.pos.le
    linarith
  · exact mul_le_mul_of_nonneg_right ht.2 (le_max_right _ _)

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
  obtain ⟨C₁, hC₁⟩ := exists_amalgamNorm_sup1_le (E := Cn n)
  obtain ⟨C₂, hC₂⟩ := exists_tsum_le (Cn n)
  set Θ : Cn n → ℝ≥0∞ := fun x ↦ sup1 U (-x)
  have hΘ : amalgamNorm Θ < ∞ := by
    rw [amalgamNorm_comp_neg]
    exact (hC₁ U).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hU)
  have key : ∀ z₀ : Cn n, ∃ u : J → ℝ, Summable u ∧
      ∀ j, ∀ z ∈ ball z₀ 1, ‖β j * f j z‖ ≤ u j := by
    intro z₀
    have hsum : ∑' j, sup1 U (z₀ - y j) ≠ ∞ := by
      have h1 := hC₂ Θ N y hy z₀
      simp only [Θ, neg_sub] at h1
      exact (h1.trans_lt (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.natCast_lt_top N)) hΘ)).ne
    obtain ⟨E, hE⟩ := (isCompact_closedBall z₀ 1).exists_bound_of_continuousOn
      (Real.continuous_exp.comp hφ).continuousOn
    refine ⟨fun j ↦ B * E * (sup1 U (z₀ - y j)).toReal,
      (ENNReal.summable_toReal hsum).mul_left _, fun j z hz ↦ ?_⟩
    have h1 : ENNReal.ofReal (‖f j z‖ * Real.exp (-φ z)) ≤ sup1 U (z₀ - y j) := by
      refine (h j z).trans (le_sup1_of_mem_ball U ?_)
      rwa [mem_ball, dist_sub_right]
    have h2 := (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_tsum_ne_top hsum j)).1 h1
    have h3 : Real.exp (φ z) ≤ E := by
      have := hE z (ball_subset_closedBall hz)
      rwa [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le] at this
    have h4 : ‖f j z‖ = ‖f j z‖ * Real.exp (-φ z) * Real.exp (φ z) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    calc ‖β j * f j z‖ = ‖β j‖ * ‖f j z‖ := norm_mul _ _
      _ ≤ B * ((sup1 U (z₀ - y j)).toReal * E) := by
          refine mul_le_mul (hβ j) ?_ (norm_nonneg _) B.coe_nonneg
          rw [h4]
          exact mul_le_mul h2 h3 (Real.exp_pos _).le ENNReal.toReal_nonneg
      _ = B * E * (sup1 U (z₀ - y j)).toReal := by ring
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
