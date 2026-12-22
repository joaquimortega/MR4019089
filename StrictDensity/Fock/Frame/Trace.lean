/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.Frame.Basic

/-!
# Tools for the density conditions

The quadratic form of the inverse of a Gram matrix, and the number of points and the mass of a
ball.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ} {m M : ℝ} {φ : Cn n → ℝ} {Λ : Set (Cn n)}

/-- For a system `k` whose Gram matrix has the inverse `B`, the quadratic form of `B` evaluated at
the coefficients `⟪k_i, h⟫` is bounded by `‖h‖²`: it is the square of the norm of the projection
of `h` onto the span. -/
theorem norm_tsum_gram_inverse_le {J H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (k : J → H) (B : J → J → ℂ) (h : H) {R : ℝ}
    (hk : ∀ i, ‖k i‖ ≤ R)
    (hs : Summable fun q : J × J ↦ ‖B q.1 q.2‖ * ‖inner ℂ (k q.2) h‖)
    (hinv : open scoped Classical in
      ∀ i j, ∑' l, inner ℂ (k i) (k l) * B l j = if i = j then 1 else 0) :
    ‖∑' q : J × J, inner ℂ h (k q.1) * B q.1 q.2 * inner ℂ (k q.2) h‖ ≤ ‖h‖ ^ 2 := by
  classical
  set b : J → ℂ := fun j ↦ inner ℂ (k j) h
  set c : J → ℂ := fun i ↦ ∑' j, B i j * b j
  have hs' : Summable fun q : J × J ↦ ‖B q.1 q.2 * b q.2‖ :=
    hs.congr fun q ↦ (norm_mul _ _).symm
  have hsc : Summable fun i ↦ ‖c i‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hs'.prod
    exact norm_tsum_le_tsum_norm (hs'.prod_factor i)
  have hsv : Summable fun i ↦ c i • k i := by
    refine Summable.of_norm_bounded (hsc.mul_right R) fun i ↦ ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hk i) (norm_nonneg _)
  set v : H := ∑' i, c i • k i with hv
  have hinner (u : H) : inner ℂ u v = ∑' i, c i * inner ℂ u (k i) := by
    rw [hv, ← innerSL_apply_apply ℂ, ContinuousLinearMap.map_tsum _ hsv]
    exact tsum_congr fun i ↦ by rw [innerSL_apply_apply, inner_smul_right]
  have hkv (l : J) : inner ℂ (k l) v = b l := by
    have hG : Summable (Function.uncurry fun i j ↦
        inner ℂ (k l) (k i) * (B i j * b j)) := by
      refine Summable.of_norm_bounded (hs'.mul_left (‖k l‖ * R)) fun q ↦ ?_
      rw [Function.uncurry, norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (hk _) (norm_nonneg _)
    calc inner ℂ (k l) v = ∑' i, ∑' j, inner ℂ (k l) (k i) * (B i j * b j) := by
          rw [hinner]
          refine tsum_congr fun i ↦ ?_
          rw [tsum_mul_left, mul_comm]
      _ = ∑' j, ∑' i, inner ℂ (k l) (k i) * (B i j * b j) := hG.tsum_comm.symm
      _ = ∑' j, (if l = j then b j else 0) := by
          refine tsum_congr fun j ↦ ?_
          simp only [← mul_assoc]
          rw [tsum_mul_right, hinv l j, ite_mul, one_mul, zero_mul]
      _ = b l := by simp [eq_comm (a := l)]
  have horth : inner ℂ v (h - v) = 0 := by
    have h1 : inner ℂ (h - v) v = 0 := by
      rw [hinner]
      refine (tsum_congr fun i ↦ ?_).trans tsum_zero
      rw [← inner_conj_symm, inner_sub_right, hkv i, sub_self, map_zero, mul_zero]
    rw [← inner_conj_symm, h1, map_zero]
  have hvh : inner ℂ v h = inner ℂ v v := by
    rwa [inner_sub_right, sub_eq_zero] at horth
  have hsum : ∑' q : J × J, inner ℂ h (k q.1) * B q.1 q.2 * b q.2 = inner ℂ h v := by
    have h1 : Summable fun q : J × J ↦ inner ℂ h (k q.1) * B q.1 q.2 * b q.2 := by
      refine Summable.of_norm_bounded (hs'.mul_left (‖h‖ * R)) fun q ↦ ?_
      rw [mul_assoc, norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (hk _) (norm_nonneg _)
    rw [h1.tsum_prod, hinner]
    refine tsum_congr fun i ↦ ?_
    simp only [mul_assoc]
    rw [tsum_mul_left, mul_comm]
  have hreal : inner ℂ h v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hvh, inner_self_eq_norm_sq_to_K, map_pow]
    simp
  have hle : ‖v‖ ≤ ‖h‖ := by
    have h1 : ‖v‖ ^ 2 ≤ ‖v‖ * ‖h‖ := by
      have h2 := norm_inner_le_norm (𝕜 := ℂ) v h
      rwa [hvh, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h2
    rcases (norm_nonneg v).eq_or_lt with h0 | h0
    · rw [← h0]
      exact norm_nonneg _
    · rw [sq] at h1
      exact le_of_mul_le_mul_left h1 h0
  rw [hsum, hreal, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- The number of points of a relatively separated set in a ball, and the mass of the ball. -/
theorem exists_count_and_mass (hφ : IsWeight m M φ) (hΛ : IsRelativelySeparated Λ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (a : Cn n) (r : ℝ), 1 ≤ r → ∃ (s : Finset Λ) (μ : ℝ),
      (∀ x : Λ, x ∈ s ↔ (x : Cn n) ∈ ball a r) ∧
      ((Λ ∩ ball a r).encard : ℝ≥0∞) = (s.card : ℝ≥0∞) ∧
      bergmanMass φ a r = ENNReal.ofReal μ ∧
      ∫ z in ball a r, normKernel φ z z = (μ : ℂ) ∧
      c₁ * r ^ Module.finrank ℝ (Cn n) ≤ μ := by
  obtain ⟨c, C, hc, -, hker⟩ := exists_normKernel_bounds n hφ.pos M
  obtain ⟨hdiag, -⟩ := hker φ hφ
  obtain ⟨N, hN⟩ := isRelativelySeparated_iff.1 hΛ
  set V₁ : ℝ≥0∞ := volume (ball (0 : Cn n) 1)
  have hV₁t : V₁ ≠ ∞ := measure_ball_lt_top.ne
  have hV₁r : 0 < V₁.toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' hV₁t
  refine ⟨c * V₁.toReal, mul_pos hc hV₁r, fun a r hr ↦ ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  set g : Cn n → ℝ := fun z ↦ (normKernel φ z z).re with hg
  have hgc : Continuous g := continuous_re.comp
    ((continuous_normKernel hφ).comp (continuous_id.prodMk continuous_id))
  have hgint : IntegrableOn g (ball a r) volume :=
    (hgc.continuousOn.integrableOn_compact (isCompact_closedBall a r)).mono_set
      ball_subset_closedBall
  have hg0 (z : Cn n) : 0 ≤ g z := hc.le.trans (hdiag z)
  have hfin : ((↑) ⁻¹' ball a r : Set Λ).Finite := by
    obtain ⟨N', hN'⟩ := IsRelSep.exists_encard_le (E := Cn n) N r
    exact finite_of_encard_le_coe (hN' hN a)
  refine ⟨hfin.toFinset, ∫ z in ball a r, g z, fun x ↦ hfin.mem_toFinset, ?_, ?_, ?_, ?_⟩
  · have h1 : (Λ ∩ ball a r).encard = (((↑) ⁻¹' ball a r : Set Λ)).encard := by
      rw [← Subtype.val_injective.encard_image, Subtype.image_preimage_coe]
    rw [h1, hfin.encard_eq_coe_toFinset_card]
    rfl
  · rw [ofReal_integral_eq_lintegral_ofReal hgint (.of_forall hg0), bergmanMass]
    refine lintegral_congr fun z ↦ ?_
    rw [hg]
    simp only
    rw [normKernel, re_mul_ofReal, show -φ z - φ z = -2 * φ z by ring]
  · rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [hg]
    rw [← inner_kHat_kHat hφ z z, inner_self_eq_norm_sq_to_K]
    norm_cast
  · have h1 : ∫ _ in ball a r, c ≤ ∫ z in ball a r, g z :=
      setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hgint measurableSet_ball
        fun z _ ↦ hdiag z
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Measure.addHaar_ball_of_pos volume a hr0,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    refine le_of_eq_of_le ?_ h1
    ring

end SD
