/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.Counterexample.Weight
public import StrictDensity.Fock.Deformation
public import StrictDensity.Fock.Sharp

/-!
# The printed Theorem 1.4 is false

A weight on `ℂ` whose curvature alternates between `1` and `4` on wider and wider strips, a
sampling set none of whose dilates by `1 + 1/(j+1)` is sampling, and an interpolating set whose
dilates are not interpolating for large `j`. So the hypothesis `IsCompatibleDeformation` is needed
in Theorem 1.4. The weight and the estimates of its Bergman mass are in
`Fock/Counterexample/Weight`.

## Implementation notes

* NOTEBOOK: the printed Theorem 1.4 is false (both parts), already for dilations in the plane.
* The set of part (a) is any sampling set of upper density `< 2`, the one of part (b) any
  interpolating set of lower density `> 7/8`; both exist by Theorem 1.1 (`Fock/Sharp`). The
  contradiction comes from counting the points of a dilate in a large ball, with Theorem 2.1.
* In part (b) the estimate holds for all `j ≥ 1` (the plan asks for `j ≥ 9`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH Counterexample

namespace Counterexample

/-- The dilation by a positive factor turns the points of a ball into those of a smaller ball. -/
private lemma encard_image_smul_inter_ball {a : ℝ} (ha : 0 < a) (Λ : Set (Cn 1)) (z : Cn 1)
    (r : ℝ) :
    (((fun w ↦ (a : ℂ) • w) '' Λ) ∩ ball z r).encard =
      (Λ ∩ ball ((a⁻¹ : ℝ) • z) (r / a)).encard := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h : (fun w : Cn 1 ↦ (a : ℂ) • w) ⁻¹' ball z r = ball ((a⁻¹ : ℝ) • z) (r / a) := by
    ext w
    have he : (a : ℂ) • w - z = a • (w - (a⁻¹ : ℝ) • z) := by
      rw [smul_sub, smul_inv_smul₀ ha.ne', Complex.coe_smul]
    rw [mem_preimage, mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, he, norm_smul,
      Real.norm_of_nonneg ha.le, lt_div_iff₀' ha]
  rw [← h, ← image_inter_preimage, (smul_right_injective (Cn 1) ha').injOn.encard_image]

/-- The two strips that are compared: the point `x₀` lies in `[P, 4P]` and `x₀ / a` in
`[P/4, P]`, both far from the ends. -/
private lemma mem_Icc_of_scales {a P ρ : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hρ : 0 ≤ ρ)
    (hP : ρ + 1 ≤ (a - 1) / 4 * P) :
    (∀ x ∈ Icc (P * (a + 1) / 2 - ρ) (P * (a + 1) / 2 + ρ), x ∈ Icc (P + 1) (4 * P - 1)) ∧
      ∀ x ∈ Icc (a⁻¹ * (P * (a + 1) / 2) - ρ) (a⁻¹ * (P * (a + 1) / 2) + ρ),
        x ∈ Icc (P / 4 + 1) (P - 1) := by
  have hP0 : 0 < P := by
    by_contra h
    have : (a - 1) / 4 * P ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 h)
    linarith
  have h4 : (a - 1) / 4 * P ≤ P / 4 := by nlinarith
  have ha0 : 0 < a := by linarith
  set y := a⁻¹ * (P * (a + 1) / 2)
  have hay : a * y = P * (a + 1) / 2 := mul_inv_cancel_left₀ ha0.ne' _
  have hy1 : 3 / 4 * P ≤ y := by
    refine le_of_mul_le_mul_left ?_ ha0
    rw [hay]
    nlinarith
  have hy2 : (a - 1) / 4 * P ≤ P - y := by
    refine le_of_mul_le_mul_left ?_ ha0
    rw [mul_sub a P y, hay]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 ha2)) hP0.le]
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, fun x hx ↦ ⟨?_, ?_⟩⟩
  · nlinarith [hx.1]
  · nlinarith [hx.2]
  · linarith [hx.1]
  · linarith [hx.2]

/-- For a large scale the ball around `x₀` lies in the strip of index `k + 1` and the ball around
`x₀ / a` in the strip of index `k`. -/
private lemma bump_scales {a ρ : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hρ : 0 ≤ ρ) {k : ℕ}
    (hP : ρ + 1 ≤ (a - 1) / 4 * 4 ^ (k + 1)) {s t : ℝ}
    (hs : ∀ x ∈ Icc ((4 : ℝ) ^ (k + 1) + 1) (4 ^ (k + 1 + 1) - 1), bump x = s)
    (ht : ∀ x ∈ Icc ((4 : ℝ) ^ k + 1) (4 ^ (k + 1) - 1), bump x = t) :
    ∃ z : Cn 1,
      (∀ x ∈ Icc ((z 0).re - ρ) ((z 0).re + ρ), bump x = s) ∧
        ∀ x ∈ Icc ((((a⁻¹ : ℝ) • z) 0).re - ρ) ((((a⁻¹ : ℝ) • z) 0).re + ρ), bump x = t := by
  obtain ⟨h1, h2⟩ := mem_Icc_of_scales ha1 ha2 hρ hP
  set z : Cn 1 := EuclideanSpace.single 0 ((4 ^ (k + 1) * (a + 1) / 2 : ℝ) : ℂ) with hz
  have hz0 : (z 0).re = 4 ^ (k + 1) * (a + 1) / 2 := by
    simp only [hz, PiLp.single_apply, ite_true, ofReal_re]
  have hz1 : (((a⁻¹ : ℝ) • z) 0).re = a⁻¹ * (4 ^ (k + 1) * (a + 1) / 2) := by
    rw [PiLp.smul_apply, smul_re, hz0, smul_eq_mul]
  refine ⟨z, fun x hx ↦ hs x ?_, fun x hx ↦ ht x ?_⟩
  · rw [hz0] at hx
    have := h1 x hx
    rwa [pow_succ' (4 : ℝ) (k + 1)]
  · rw [hz1] at hx
    have := h2 x hx
    rwa [show (4 : ℝ) ^ k = 4 ^ (k + 1) / 4 by ring]

/-- There are large powers of `4` with an exponent of each parity. -/
private lemma exists_le_pow (T : ℝ) (e : ℕ) : ∃ m : ℕ, T ≤ 4 ^ (2 * m + e + 1) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 4)
  exact ⟨m, hm.le.trans (pow_le_pow_right₀ (by norm_num) (by lia))⟩

private lemma bump_even {k : ℕ} (hk : Even k) :
    ∀ x ∈ Icc ((4 : ℝ) ^ k + 1) (4 ^ (k + 1) - 1), bump x = 0 := fun x hx ↦
  bump_eq_zero hk ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- A sampling set of upper density `< 2` has no sampling dilates by `a ∈ (1, 2]`. -/
private lemma not_isSamplingSeq_image {Λ : Set (Cn 1)} (hΛ : upperDensity weight Λ < 2) {a : ℝ}
    (ha1 : 1 < a) (ha2 : a ≤ 2) :
    ¬ IsSamplingSeq weight 2 ((fun w ↦ (a : ℂ) • w) '' Λ) := by
  intro hS
  have ha0 : 0 < a := by linarith
  obtain ⟨D₀, hD0, hm0⟩ := exists_bergmanMass_strip (s := 0) (.inl rfl)
  obtain ⟨D₁, hD1, hm1⟩ := exists_bergmanMass_strip (s := 1) (.inr rfl)
  -- the two counting estimates for large radii
  have hA : ∀ᶠ s : ℝ in atTop, ∀ u,
      ((Λ ∩ ball u s).encard : ℝ≥0∞) ≤ 2 * bergmanMass weight u s := by
    filter_upwards [eventually_lt_of_limsup_lt hΛ] with s hs u
    exact (ENNReal.div_le_iff_le_mul (.inr ENNReal.ofNat_ne_top) (.inr two_ne_zero)).1
      ((le_iSup (fun u ↦ ((Λ ∩ ball u s).encard : ℝ≥0∞) / bergmanMass weight u s) u).trans hs.le)
  have hB : ∀ᶠ r : ℝ in atTop, ∀ z, ENNReal.ofReal (7 / 8) * bergmanMass weight z r ≤
      ((((fun w ↦ (a : ℂ) • w) '' Λ) ∩ ball z r).encard : ℝ≥0∞) := by
    have h : ENNReal.ofReal (7 / 8) <
        lowerDensity weight ((fun w ↦ (a : ℂ) • w) '' Λ) :=
      (ENNReal.ofReal_lt_one.2 (by norm_num)).trans_le (one_le_lowerDensity isWeight_weight hS)
    filter_upwards [eventually_lt_of_lt_liminf h] with r hr z
    exact ENNReal.mul_le_of_le_div (hr.le.trans (iInf_le _ z))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hA
  obtain ⟨r, hrB, hrR, hr0⟩ :=
    (hB.and ((eventually_ge_atTop (2 * R₀)).and (eventually_gt_atTop 0))).exists
  have hra : R₀ ≤ r / a := by
    rw [le_div_iff₀ ha0]
    rcases le_total R₀ 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h ha0.le).trans hr0.le
    · exact (mul_le_mul_of_nonneg_left ha2 h).trans (by linarith)
  have hra' : r / a ≤ r := div_le_self hr0.le ha1.le
  -- the two strips
  set ρ := r + D₀ + D₁
  obtain ⟨m, hm⟩ := exists_le_pow ((ρ + 1) * (4 / (a - 1))) 0
  have hP : ρ + 1 ≤ (a - 1) / 4 * 4 ^ (2 * m + 0 + 1) := by
    have : 0 < a - 1 := by linarith
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
    field_simp
  obtain ⟨z, hz1, hz0⟩ := bump_scales ha1.le ha2 (by positivity) hP (s := 1) (t := 0)
    (fun x hx ↦ bump_eq_one (by simp [parity_simps]) hx) (bump_even (by simp))
  have hlow := (hm1 z r fun x hx ↦ hz1 x
    ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
  have hupp := (hm0 ((a⁻¹ : ℝ) • z) (r / a) fun x hx ↦ hz0 x
    ⟨by linarith [hx.1], by linarith [hx.2]⟩).2
  -- the count
  have hvol : volume (ball ((a⁻¹ : ℝ) • z) (r / a)) ≤ volume (ball z r) := by
    rw [Measure.addHaar_ball_center volume ((a⁻¹ : ℝ) • z), Measure.addHaar_ball_center volume z]
    exact measure_mono (ball_subset_ball hra')
  have hchain : ENNReal.ofReal (7 / 8) *
        (ENNReal.ofReal ((1 + 3 * 1) * kappa - kappa / 8) * volume (ball z r)) ≤
      2 * (ENNReal.ofReal ((1 + 3 * 0) * kappa + kappa / 8) * volume (ball z r)) := by
    refine (mul_le_mul_right hlow _).trans ((hrB z).trans ?_)
    rw [encard_image_smul_inter_ball ha0]
    exact (hR₀ _ hra _).trans (mul_le_mul_right (hupp.trans (mul_le_mul_right hvol _)) _)
  have hκ := kappa_pos
  rw [← mul_assoc, ← mul_assoc, ENNReal.mul_le_mul_iff_left
    (measure_ball_pos volume z hr0).ne' measure_ball_lt_top.ne,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hchain
  linarith

/-- An interpolating set of lower density `> 7/8` has no interpolating dilates by
`a ∈ (1, 3/2]`. -/
private lemma not_isInterpolatingSeq_image {Λ : Set (Cn 1)}
    (hΛ : ENNReal.ofReal (7 / 8) < lowerDensity weight Λ) {a : ℝ} (ha1 : 1 < a)
    (ha2 : a ≤ 3 / 2) : ¬ IsInterpolatingSeq weight 2 ((fun w ↦ (a : ℂ) • w) '' Λ) := by
  intro hS
  have ha0 : 0 < a := by linarith
  obtain ⟨D₀, hD0, hm0⟩ := exists_bergmanMass_strip (s := 0) (.inl rfl)
  obtain ⟨D₁, hD1, hm1⟩ := exists_bergmanMass_strip (s := 1) (.inr rfl)
  have hA : ∀ᶠ s : ℝ in atTop, ∀ u,
      ENNReal.ofReal (7 / 8) * bergmanMass weight u s ≤ ((Λ ∩ ball u s).encard : ℝ≥0∞) := by
    filter_upwards [eventually_lt_of_lt_liminf hΛ] with s hs u
    exact ENNReal.mul_le_of_le_div (hs.le.trans (iInf_le _ u))
  have hB : ∀ᶠ r : ℝ in atTop, ∀ z,
      ((((fun w ↦ (a : ℂ) • w) '' Λ) ∩ ball z r).encard : ℝ≥0∞) ≤
        ENNReal.ofReal (9 / 8) * bergmanMass weight z r := by
    have h : upperDensity weight ((fun w ↦ (a : ℂ) • w) '' Λ) < ENNReal.ofReal (9 / 8) :=
      (upperDensity_le_one isWeight_weight hS).trans_lt (ENNReal.one_lt_ofReal.2 (by norm_num))
    filter_upwards [eventually_lt_of_limsup_lt h] with r hr z
    exact (ENNReal.div_le_iff_le_mul (.inr ENNReal.ofReal_ne_top)
      (.inr (ENNReal.ofReal_pos.2 (by norm_num)).ne')).1
      ((le_iSup (fun u ↦ ((((fun w ↦ (a : ℂ) • w) '' Λ) ∩ ball u r).encard : ℝ≥0∞) /
        bergmanMass weight u r) z).trans hr.le)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hA
  obtain ⟨r, hrB, hrR, hr0⟩ :=
    (hB.and ((eventually_ge_atTop (2 * R₀)).and (eventually_gt_atTop 0))).exists
  have hra : R₀ ≤ r / a := by
    rw [le_div_iff₀ ha0]
    rcases le_total R₀ 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h ha0.le).trans hr0.le
    · exact (mul_le_mul_of_nonneg_left ha2 h).trans (by linarith)
  have hra' : r / a ≤ r := div_le_self hr0.le ha1.le
  set ρ := r + D₀ + D₁
  obtain ⟨m, hm⟩ := exists_le_pow ((ρ + 1) * (4 / (a - 1))) 1
  have hP : ρ + 1 ≤ (a - 1) / 4 * 4 ^ (2 * m + 1 + 1) := by
    have : 0 < a - 1 := by linarith
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
    field_simp
  obtain ⟨z, hz0, hz1⟩ := bump_scales ha1.le (ha2.trans (by norm_num)) (by positivity) hP
    (s := 0) (t := 1) (bump_even (by simp [parity_simps]))
    (fun x hx ↦ bump_eq_one (by simp) hx)
  have hupp := (hm0 z r fun x hx ↦ hz0 x
    ⟨by linarith [hx.1], by linarith [hx.2]⟩).2
  have hlow := (hm1 ((a⁻¹ : ℝ) • z) (r / a) fun x hx ↦ hz1 x
    ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
  have hvol : volume (ball ((a⁻¹ : ℝ) • z) (r / a)) =
      ENNReal.ofReal ((a⁻¹) ^ 2) * volume (ball z r) := by
    have hd : Module.finrank ℝ (Cn 1) = 2 := by
      rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    rw [div_eq_inv_mul, Measure.addHaar_ball_mul_of_pos volume _ (inv_pos.2 ha0), hd,
      Measure.addHaar_ball_center volume z]
  have hchain : ENNReal.ofReal (7 / 8) *
        (ENNReal.ofReal ((1 + 3 * 1) * kappa - kappa / 8) *
          (ENNReal.ofReal ((a⁻¹) ^ 2) * volume (ball z r))) ≤
      ENNReal.ofReal (9 / 8) *
        (ENNReal.ofReal ((1 + 3 * 0) * kappa + kappa / 8) * volume (ball z r)) := by
    rw [← hvol]
    refine (mul_le_mul_right hlow _).trans ((hR₀ _ hra _).trans ?_)
    rw [← encard_image_smul_inter_ball ha0]
    exact (hrB z).trans (mul_le_mul_right hupp _)
  have hκ := kappa_pos
  have h1 : (0 : ℝ) ≤ (1 + 3 * 1) * kappa - kappa / 8 := by linarith
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ENNReal.mul_le_mul_iff_left
    (measure_ball_pos volume z hr0).ne' measure_ball_lt_top.ne,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) h1),
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hchain
  have h2 : (4 / 9 : ℝ) ≤ (a⁻¹) ^ 2 := by
    have : (2 / 3 : ℝ) ≤ a⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) ha0]
      linarith
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 8) h1)]

end Counterexample

/-- **Theorem 1.4 as printed is false**, in both parts, for dilations of the plane. -/
theorem exists_weight_not_stable :
    ∃ φ : Cn 1 → ℝ, IsWeight 1 4 φ ∧
      (∃ Λ : Set (Cn 1), IsSamplingSeq φ 2 Λ ∧
        IsLipschitzDeformation (fun (j : ℕ) z ↦ ((1 + 1 / (j + 1 : ℝ) : ℝ) : ℂ) • z) Λ ∧
        ∀ j : ℕ, ¬ IsSamplingSeq φ 2 ((fun z ↦ ((1 + 1 / (j + 1 : ℝ) : ℝ) : ℂ) • z) '' Λ)) ∧
      ∃ Λ : Set (Cn 1), IsInterpolatingSeq φ 2 Λ ∧
        IsLipschitzDeformation (fun (j : ℕ) z ↦ ((1 + 1 / (j + 1 : ℝ) : ℝ) : ℂ) • z) Λ ∧
        ∀ᶠ j : ℕ in atTop,
          ¬ IsInterpolatingSeq φ 2 ((fun z ↦ ((1 + 1 / (j + 1 : ℝ) : ℝ) : ℂ) • z) '' Λ) := by
  have ht : Tendsto (fun j : ℕ ↦ 1 + 1 / (j + 1 : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  have h1 (j : ℕ) : 1 < 1 + 1 / (j + 1 : ℝ) := lt_add_of_pos_right 1 (by positivity)
  obtain ⟨Λ, hΛ, hΛd⟩ : ∃ Λ : Set (Cn 1), IsSamplingSeq weight 2 Λ ∧
      upperDensity weight Λ < 2 := by
    have h : ⨅ (Λ : Set (Cn 1)) (_ : IsSamplingSeq weight 2 Λ), upperDensity weight Λ < 2 :=
      (iInf_upperDensity_eq_one isWeight_weight).trans_lt ENNReal.one_lt_two
    simpa only [iInf_lt_iff, exists_prop] using h
  obtain ⟨Γ, hΓ, hΓd⟩ : ∃ Γ : Set (Cn 1), IsInterpolatingSeq weight 2 Γ ∧
      ENNReal.ofReal (7 / 8) < lowerDensity weight Γ := by
    have h : ENNReal.ofReal (7 / 8) <
        ⨆ (Γ : Set (Cn 1)) (_ : IsInterpolatingSeq weight 2 Γ), lowerDensity weight Γ :=
      (ENNReal.ofReal_lt_one.2 (by norm_num)).trans_eq
        (iSup_lowerDensity_eq_one isWeight_weight).symm
    simpa only [lt_iSup_iff, exists_prop] using h
  refine ⟨weight, isWeight_weight, ⟨Λ, hΛ, isLipschitzDeformation_dilation ht Λ, fun j ↦ ?_⟩,
    Γ, hΓ, isLipschitzDeformation_dilation ht Γ, ?_⟩
  · refine not_isSamplingSeq_image hΛd (h1 j) ?_
    have : 1 / (j + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [j.cast_nonneg (α := ℝ)]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with j hj
    refine not_isInterpolatingSeq_image hΓd (h1 j) ?_
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have : 1 / (j + 1 : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
    linarith

end SD
