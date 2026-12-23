/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.Kernel

/-!
# Size control of the weights

Lemma 2.4 and Proposition 2.6: after a change of gauge a weight grows at most like
`|z|² log |z|`.

## Implementation notes

* The proof of Lemma 2.4 glues gauges on the balls of radius `2 ^ (k + 1)`: the gauges come from
  `exists_global_gauge` applied to the rescaled weights (`FH.IsWeight.comp_smul`), and the series of
  the differences of consecutive gauges, minus their Taylor polynomials of degree `2`, converges
  locally uniformly.
* The Taylor coefficients are bounded by the Borel–Carathéodory theorem and Cauchy's estimate on
  the circle of radius `¾` of the full one.
* `density_gauge` uses `fockKernel_translate` with translation `0`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

/-! ### Scaling of weights -/

/-- The weight `z ↦ t φ(s z)` has the bounds of `φ` multiplied by `t s²`. -/
theorem _root_.FH.IsWeight.comp_smul {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) :
    IsWeight (t * s ^ 2 * m) (t * s ^ 2 * M) fun z ↦ t * φ ((s : ℂ) • z) := by
  set c : ℂ := ((s⁻¹ : ℝ) : ℂ) with hc
  set d := Module.finrank ℝ (Cn n)
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have htest : ∀ χ : Cn n → ℝ, IsTest univ χ → IsTest univ fun w ↦ χ (c • w) := fun χ hχ ↦ by
    have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hs.ne')
    refine ⟨hχ.contDiff.comp ((contDiff_id (𝕜 := ℝ)).const_smul c), ?_, subset_univ _⟩
    exact hχ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero c hc0)
  have hsub : ∀ f : Cn n → ℝ, ∫ z, f ((s : ℂ) • z) = (s ^ d)⁻¹ * ∫ w, f w := fun f ↦ by
    simp only [Complex.coe_smul]
    rw [Measure.integral_comp_smul_of_nonneg volume f s (hR := hs.le), smul_eq_mul]
  have key : ∀ χ : Cn n → ℝ, IsTest univ χ → ∀ v : Cn n,
      ∫ z, t * φ ((s : ℂ) • z) * levi χ z v =
        t * s ^ 2 * (s ^ d)⁻¹ * ∫ w, φ w * levi (fun y ↦ χ (c • y)) w v := fun χ hχ v ↦ by
    have hlevi : ∀ w, levi (fun y ↦ χ (c • y)) w v = (s⁻¹) ^ 2 * levi χ (c • w) v := fun w ↦ by
      have hχ2 : ContDiffAt ℝ 2 χ (c • w) := (hχ.contDiff.of_le (by norm_cast)).contDiffAt
      have hfd : fderiv ℂ (fun y : Cn n ↦ c • y) w v = c • v := by
        rw [show (fun y : Cn n ↦ c • y) = ⇑(c • ContinuousLinearMap.id ℂ (Cn n)) from rfl,
          ContinuousLinearMap.fderiv]
        rfl
      rw [levi_comp_analyticAt (h := fun y : Cn n ↦ c • y) hχ2 (analyticAt_id.const_smul (c := c)),
        hfd, levi_smul hχ2, hc, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
    have h1 : ∀ z, t * φ ((s : ℂ) • z) * levi χ z v =
        (fun w ↦ t * s ^ 2 * (φ w * levi (fun y ↦ χ (c • y)) w v)) ((s : ℂ) • z) := fun z ↦ by
      have h2 : c • (s : ℂ) • z = z := by
        rw [hc, Complex.ofReal_inv, inv_smul_smul₀ hsc]
      simp only [hlevi, h2]
      field_simp
    simp_rw [h1]
    rw [hsub (fun w ↦ t * s ^ 2 * (φ w * levi (fun y ↦ χ (c • y)) w v)), integral_const_mul]
    ring
  have hint : ∀ χ : Cn n → ℝ, ∫ w, χ (c • w) = s ^ d * ∫ z, χ z := fun χ ↦ by
    have h := hsub fun w ↦ χ (c • w)
    have h2 : ∀ z : Cn n, c • (s : ℂ) • z = z := fun z ↦ by
      rw [hc, Complex.ofReal_inv, inv_smul_smul₀ hsc]
    simp only [h2] at h
    rw [h, mul_inv_cancel_left₀ (pow_ne_zero _ hs.ne')]
  have hcancel : ∀ a I : ℝ,
      t * s ^ 2 * (s ^ d)⁻¹ * (a * (s ^ d * I)) = t * s ^ 2 * a * I := fun a I ↦ by
    have : s ^ d ≠ 0 := pow_ne_zero _ hs.ne'
    field_simp
  have hpos : 0 ≤ t * s ^ 2 * (s ^ d)⁻¹ := by positivity
  refine ⟨continuous_const.mul (hφ.continuous.comp (continuous_const_smul _)),
    mul_pos (mul_pos ht (pow_pos hs 2)) hφ.pos, fun χ hχ h0 v ↦ ?_, fun χ hχ h0 v ↦ ?_⟩
  · have h := hφ.le_integral _ (htest χ hχ) (fun w ↦ h0 _) v
    rw [hint] at h
    rw [key χ hχ v]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hpos)
    rw [hcancel]
    ring
  · have h := hφ.integral_le _ (htest χ hχ) (fun w ↦ h0 _) v
    rw [hint] at h
    rw [key χ hχ v]
    refine le_trans (mul_le_mul_of_nonneg_left h hpos) (le_of_eq ?_)
    rw [hcancel]
    ring

/-! ### Taylor polynomials of degree two -/

/-- The Taylor polynomial of degree `2` of `D` at `0`. -/
private def taylorTwo (D : Cn n → ℂ) (z : Cn n) : ℂ :=
  D 0 + fderiv ℂ D 0 z + iteratedFDeriv ℂ 2 D 0 (fun _ ↦ z) / 2

private theorem differentiable_taylorTwo (D : Cn n → ℂ) : Differentiable ℂ (taylorTwo D) := by
  have hdiag : Differentiable ℂ fun z : Cn n ↦ (fun _ : Fin 2 ↦ z) :=
    differentiable_pi.2 fun _ ↦ differentiable_id
  have h2 : Differentiable ℂ fun z : Cn n ↦ iteratedFDeriv ℂ 2 D 0 (fun _ ↦ z) := fun z ↦
    DifferentiableAt.comp (g := ⇑(iteratedFDeriv ℂ 2 D 0)) z
      ((iteratedFDeriv ℂ 2 D 0).hasFDerivAt _).differentiableAt (hdiag z)
  unfold taylorTwo
  simp only [div_eq_mul_inv]
  exact ((differentiable_const _).add (fderiv ℂ D 0).differentiable).add (h2.mul_const _)

/-- The restriction of an entire function to a complex line through `0`: its first Taylor terms are
those of `taylorTwo`. -/
private theorem sum_range_three_eq_taylorTwo {D : Cn n → ℂ} (hD : Differentiable ℂ D) (z : Cn n) :
    ∑ k ∈ Finset.range 3,
        (k.factorial : ℂ)⁻¹ • (1 - 0 : ℂ) ^ k • iteratedDeriv k (fun t : ℂ ↦ D (t • z)) 0 =
      taylorTwo D z := by
  have han : AnalyticOnNhd ℂ D univ :=
    hD.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ
  have hcd : ContDiff ℂ 2 D :=
    contDiff_iff_contDiffAt.2 fun x ↦ (han x (mem_univ _)).contDiffAt
  set L : ℂ →L[ℂ] Cn n := (ContinuousLinearMap.id ℂ ℂ).smulRight z with hL
  have hk : ∀ k ≤ 2, iteratedDeriv k (fun t : ℂ ↦ D (t • z)) 0 =
      iteratedFDeriv ℂ k D 0 (fun _ ↦ z) := fun k hk ↦ by
    have h := L.iteratedFDeriv_comp_right hcd 0 (i := k) (by exact_mod_cast hk)
    rw [iteratedDeriv_eq_iteratedFDeriv, show (fun t : ℂ ↦ D (t • z)) = D ∘ L from rfl, h]
    simp [hL]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sub_zero, one_pow, one_smul]
  rw [hk 0 (by norm_num), hk 1 (by norm_num), hk 2 le_rfl]
  simp [taylorTwo, iteratedFDeriv_one_apply, div_eq_inv_mul]

/-- One-variable bound of the Taylor coefficients of a holomorphic function by its real part. -/
private theorem norm_iteratedDeriv_le_of_re_sub_le {g : ℂ → ℂ} {R B : ℝ} (hR : 0 < R)
    (hg : Differentiable ℂ g) (hB : 0 ≤ B) (h : ∀ t ∈ ball (0 : ℂ) R, (g t - g 0).re ≤ B)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖iteratedDeriv k g 0‖ ≤ k.factorial * (6 * B * (4 / (3 * R)) ^ k) := by
  set f : ℂ → ℂ := fun t ↦ g t - g 0 with hf
  have hfd : Differentiable ℂ f := hg.sub_const _
  have hder : iteratedDeriv k f 0 = iteratedDeriv k g 0 := by
    have : f = fun t ↦ -g 0 + g t := by
      funext t
      rw [hf]
      ring
    rw [this, iteratedDeriv_const_add (by omega : 0 < k)]
  set ρ : ℝ := 3 * R / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρR : ρ < R := by linarith
  set c : ℝ := k.factorial * (6 * (4 / (3 * R)) ^ k) with hc
  have hmain : ∀ ε : ℝ, 0 < ε → ‖iteratedDeriv k g 0‖ ≤ c * (B + ε) := fun ε hε ↦ by
    have hsph : ∀ t ∈ sphere (0 : ℂ) ρ, ‖f t‖ ≤ 6 * (B + ε) := fun t ht ↦ by
      rw [mem_sphere_zero_iff_norm] at ht
      have htR : t ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, ht]
        exact hρR
      have h1 := Complex.borelCaratheodory (M := B + ε) (by linarith) hfd.differentiableOn
        (fun w hw ↦ (h w hw).trans (by linarith)) hR htR
      have h0 : f 0 = 0 := sub_self _
      rw [h0, norm_zero, zero_mul, zero_div, add_zero, ht] at h1
      refine h1.trans_eq ?_
      rw [hρ]
      field_simp
      ring
    have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) k hρ0
      hfd.diffContOnCl hsph
    rw [hder] at h2
    refine h2.trans_eq ?_
    have h3 : (4 / (3 * R)) ^ k = (ρ ^ k)⁻¹ := by
      rw [← inv_pow, hρ, inv_div]
    rw [hc, h3]
    ring
  have hlim : Tendsto (fun ε : ℝ ↦ c * (B + ε)) (𝓝[>] 0) (𝓝 (c * (B + 0))) :=
    ((continuous_const.add continuous_id).const_mul c).continuousWithinAt
  refine (ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hmain)).trans_eq ?_
  rw [hc, add_zero]
  ring

/-- Bounds for the Taylor polynomial of degree `2` of an entire function `D` with `D 0` real and
`|Re D| ≤ A` on the ball of radius `2r`, and for the remainder on the ball of radius `r`. -/
private theorem taylorTwo_bounds {D : Cn n → ℂ} (hD : Differentiable ℂ D) {A r : ℝ} (hr : 0 < r)
    (hre : ∀ w ∈ ball (0 : Cn n) (2 * r), |(D w).re| ≤ A) (him : (D 0).im = 0) (z : Cn n) :
    ‖taylorTwo D z‖ ≤ 11 * A * (1 + ‖z‖ / r) ^ 2 ∧
      (‖z‖ ≤ r → ‖D z - taylorTwo D z‖ ≤ 11 * A * (‖z‖ / r) ^ 3) := by
  have h0mem : (0 : Cn n) ∈ ball (0 : Cn n) (2 * r) := mem_ball_self (by positivity)
  have hA : 0 ≤ A := (abs_nonneg _).trans (hre 0 h0mem)
  have hD0 : ‖D 0‖ ≤ A := by
    have : D 0 = ((D 0).re : ℂ) := Complex.ext rfl (by simp [him])
    rw [this, Complex.norm_real]
    exact hre 0 h0mem
  rcases eq_or_ne z 0 with rfl | hz
  · have h : taylorTwo D 0 = D 0 := by
      have : (fun _ : Fin 2 ↦ (0 : Cn n)) = 0 := rfl
      simp [taylorTwo, this]
    refine ⟨?_, fun _ ↦ ?_⟩
    · rw [h, norm_zero, zero_div, add_zero, one_pow, mul_one]
      linarith
    · rw [h, sub_self, norm_zero, norm_zero, zero_div]
      simp
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  set g : ℂ → ℂ := fun t ↦ D (t • z) with hg
  have hgd : Differentiable ℂ g := hD.comp (differentiable_id.smul_const z)
  set R : ℝ := 2 * r / ‖z‖ with hR
  have hR0 : 0 < R := by positivity
  set q : ℝ := 2 * ‖z‖ / (3 * r) with hq
  have hq0 : 0 ≤ q := by positivity
  set a : ℕ → ℂ := fun k ↦ (k.factorial : ℂ)⁻¹ • (1 - 0 : ℂ) ^ k • iteratedDeriv k g 0 with ha
  have hcoef : ∀ k, 1 ≤ k → ‖a k‖ ≤ 12 * A * q ^ k := fun k hk ↦ by
    have hmem : ∀ t ∈ ball (0 : ℂ) R, (g t - g 0).re ≤ 2 * A := fun t ht ↦ by
      have h1 : (g t).re ≤ A := by
        refine (le_abs_self _).trans (hre _ ?_)
        rw [mem_ball_zero_iff] at ht ⊢
        rw [norm_smul]
        exact (lt_div_iff₀ hz').1 ht
      have h2 : -A ≤ (g 0).re := by
        simp only [hg, zero_smul]
        exact (abs_le.1 (hre 0 h0mem)).1
      rw [Complex.sub_re]
      linarith
    have h := norm_iteratedDeriv_le_of_re_sub_le hR0 hgd (by positivity) hmem hk
    have hqR : 4 / (3 * R) = q := by
      rw [hq, hR]
      field_simp
      ring
    rw [hqR] at h
    simp only [ha, sub_zero, one_pow, one_smul, norm_smul, norm_inv, RCLike.norm_natCast]
    rw [inv_mul_le_iff₀ (by exact_mod_cast k.factorial_pos)]
    exact h.trans_eq (by ring)
  have hsum3 : ∑ k ∈ Finset.range 3, a k = taylorTwo D z := sum_range_three_eq_taylorTwo hD z
  have hs : ‖z‖ / r = 3 / 2 * q := by
    rw [hq]
    field_simp
  constructor
  · rw [← hsum3, hs]
    have ha0 : ‖a 0‖ ≤ A := by simpa [ha, hg] using hD0
    have h1 := hcoef 1 le_rfl
    have h2 := hcoef 2 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    refine (norm_add₃_le).trans ((add_le_add (add_le_add ha0 h1) h2).trans ?_)
    have hAq : 0 ≤ A * q := mul_nonneg hA hq0
    have hAq2 : 0 ≤ A * q ^ 2 := mul_nonneg hA (sq_nonneg _)
    linear_combination 10 * hA + 21 * hAq + (51 / 4) * hAq2
  · intro hzr
    have hq2 : q ≤ 2 / 3 := by
      rw [hq, div_le_iff₀ (by positivity)]
      linarith
    have hsum : HasSum a (D z) := by
      have := Complex.hasSum_taylorSeries_of_entire hgd 0 1
      simpa only [hg, one_smul] using this
    have htail := (hasSum_nat_add_iff' 3).2 hsum
    rw [hsum3] at htail
    have hgeo : HasSum (fun k ↦ 12 * A * q ^ 3 * q ^ k) (12 * A * q ^ 3 * (1 - q)⁻¹) :=
      (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left _
    have hle : ‖D z - taylorTwo D z‖ ≤ 12 * A * q ^ 3 * (1 - q)⁻¹ := by
      rw [← htail.tsum_eq]
      refine tsum_of_norm_bounded hgeo fun k ↦ ?_
      refine (hcoef (k + 3) (by omega)).trans_eq ?_
      rw [pow_add]
      ring
    have hinv : (1 - q)⁻¹ ≤ 3 := by
      rw [inv_le_comm₀ (by linarith) three_pos]
      linarith
    refine hle.trans ((mul_le_mul_of_nonneg_left hinv (by positivity)).trans ?_)
    rw [hs]
    have hAq : 0 ≤ A * q ^ 3 := mul_nonneg hA (pow_nonneg hq0 _)
    linear_combination (9 / 8) * hAq

/-! ### Dyadic scales -/

/-- The count of the dyadic scales at the end of the proof of Lemma 2.4. -/
private theorem dyadic_count {x : ℝ} (hx : 0 ≤ x) {j : ℕ} (hj : (2 : ℝ) ^ j ≤ 2 * (1 + x)) :
    (4 : ℝ) ^ j * (111 + 220 * j) ≤ 4408 * ((1 + x) ^ 2 * Real.log (2 + x)) := by
  set L := Real.log (2 + x)
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hLl : Real.log 2 ≤ L := Real.log_le_log two_pos (by linarith)
  have hjl : (j : ℝ) * Real.log 2 ≤ Real.log 2 + L := by
    have h : (2 : ℝ) ^ j ≤ 2 * (2 + x) := hj.trans (by linarith)
    have := Real.log_le_log (by positivity) h
    rwa [Real.log_pow, Real.log_mul two_ne_zero (by positivity)] at this
  have h1 : 111 + 220 * (j : ℝ) ≤ 1102 * L := by
    have : (j : ℝ) ≤ 1 + 2 * L := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    linarith
  have h2 : (4 : ℝ) ^ j ≤ 4 * (1 + x) ^ 2 := by
    have : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [this]
    refine (pow_le_pow_left₀ (by positivity) hj 2).trans_eq ?_
    ring
  refine (mul_le_mul h2 h1 (by positivity) (by positivity)).trans_eq ?_
  ring

/-- A weight with upper bound `0` exists only in dimension `0`. -/
private lemma eq_zero_of_isWeight_zero {m : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m 0 φ) : n = 0 := by
  by_contra hn
  obtain ⟨k, hk⟩ := exists_isCutoff n (r₁ := 1 / 2) (r₂ := 1) (by norm_num) (by norm_num)
  have hK := hk.integral_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have h0 : ∀ z, 0 ≤ k z := fun z ↦ (hk.mem_Icc z).1
  set v : Cn n := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1 with hv
  have h1 := (hφ.le_integral k hk.isTest.to_univ h0 v).trans
    (hφ.integral_le k hk.isTest.to_univ h0 v)
  have hv1 : ‖v‖ = 1 := by simp [hv]
  rw [hv1] at h1
  have := mul_pos hφ.pos hK
  linarith

/-- The gauge of a weight on the ball of radius `2s`, obtained by rescaling the gauge on the ball
of radius `2` of the weights with upper bound `1`. -/
private lemma exists_gauge_scale {C₁ : ℝ}
    (hC₁ : ∀ (m : ℝ) (ψ : Cn n → ℝ), IsWeight m 1 ψ → ∃ H : Cn n → ℂ, Differentiable ℂ H ∧
      ∀ z ∈ ball (0 : Cn n) 2, |ψ z - (H z).re| ≤ C₁)
    {m M : ℝ} {φ : Cn n → ℝ} (hM : 0 < M) (hφ : IsWeight m M φ) {s : ℝ} (hs0 : 0 < s) :
    ∃ H : Cn n → ℂ, Differentiable ℂ H ∧ (H 0).im = 0 ∧
      ∀ z ∈ ball (0 : Cn n) (2 * s), |φ z - (H z).re| ≤ M * C₁ * s ^ 2 := by
  set t : ℝ := (M * s ^ 2)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have hψ := hφ.comp_smul ht0 hs0
  have h1 : t * s ^ 2 * M = 1 := by
    rw [ht]
    field_simp
  rw [h1] at hψ
  obtain ⟨G, hG, hb⟩ := hC₁ _ _ hψ
  set c : ℂ := ((M * s ^ 2 : ℝ) : ℂ) with hc
  set H : Cn n → ℂ := fun z ↦ c * G ((s : ℂ)⁻¹ • z) - ((c * G 0).im : ℂ) * I with hH
  refine ⟨H, ?_, ?_, fun z hz ↦ ?_⟩
  · exact ((hG.comp (differentiable_id.const_smul ((s : ℂ)⁻¹))).const_mul c).sub_const _
  · simp [hH]
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
  have hw : (s : ℂ)⁻¹ • z ∈ ball (0 : Cn n) 2 := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs0.le,
      inv_mul_lt_iff₀ hs0, mul_comm]
    exact hz
  have h2 := hb _ hw
  rw [smul_inv_smul₀ hsc] at h2
  have hHre : (H z).re = M * s ^ 2 * (G ((s : ℂ)⁻¹ • z)).re := by
    simp only [hH, Complex.sub_re, hc, Complex.re_ofReal_mul, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, sub_zero]
  have h3 : φ z - (H z).re = M * s ^ 2 * (t * φ z - (G ((s : ℂ)⁻¹ • z)).re) := by
    rw [hHre, ht]
    field_simp
  rw [h3, abs_mul, abs_of_pos (by positivity : 0 < M * s ^ 2)]
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)

/-- The Taylor polynomials of degree `2` of the differences of consecutive dyadic gauges, and the
remainders. -/
private lemma taylorTwo_gauge_sub_bounds {φ : Cn n → ℝ} {H : ℕ → Cn n → ℂ}
    (hH : ∀ k, Differentiable ℂ (H k)) (him : ∀ k, (H k 0).im = 0) {B : ℝ}
    (hb : ∀ k, ∀ z ∈ ball (0 : Cn n) (2 * 2 ^ k), |φ z - (H k z).re| ≤ B * 4 ^ k)
    (k : ℕ) (z : Cn n) :
    ‖taylorTwo (fun x ↦ H (k + 1) x - H k x) z‖ ≤ 11 * (5 * B) * (2 ^ k + ‖z‖) ^ 2 ∧
      (‖z‖ ≤ 2 ^ k →
        ‖H (k + 1) z - H k z - taylorTwo (fun x ↦ H (k + 1) x - H k x) z‖ ≤
          11 * (5 * B) * ‖z‖ ^ 3 * (1 / 2) ^ k) := by
  set D : Cn n → ℂ := fun x ↦ H (k + 1) x - H k x with hD
  have hs : (0 : ℝ) < 2 ^ k := by positivity
  have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hre : ∀ w ∈ ball (0 : Cn n) (2 * 2 ^ k), |(D w).re| ≤ 5 * B * 4 ^ k := fun w hw ↦ by
    have h1 := hb k w hw
    have h2 := hb (k + 1) w (ball_subset_ball (by rw [pow_succ]; linarith) hw)
    have h3 : (D w).re = (φ w - (H k w).re) - (φ w - (H (k + 1) w).re) := by
      simp only [hD, Complex.sub_re]
      ring
    rw [h3]
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    rw [pow_succ]
    ring
  have hDd : Differentiable ℂ D := (hH (k + 1)).sub (hH k)
  have h := taylorTwo_bounds hDd hs hre (by simp [hD, him]) z
  refine ⟨h.1.trans_eq ?_, fun hz ↦ (h.2 hz).trans_eq ?_⟩
  · rw [h4]
    field_simp
  · rw [h4, div_pow (1 : ℝ), one_pow]
    field_simp

/-- A series of entire functions with `‖E k z‖ ≤ A ‖z‖³ 2^{-k}` for `‖z‖ ≤ 2^k` is entire. -/
private lemma differentiable_tsum_of_norm_le_cube {E : ℕ → Cn n → ℂ}
    (hE : ∀ k, Differentiable ℂ (E k)) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ k z, ‖z‖ ≤ 2 ^ k → ‖E k z‖ ≤ A * ‖z‖ ^ 3 * (1 / 2) ^ k) :
    (∀ z, Summable fun k ↦ E k z) ∧ Differentiable ℂ fun z ↦ ∑' k, E k z := by
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ‖z‖ (one_lt_two (α := ℝ))
    refine Summable.of_norm_bounded_eventually_nat
      (summable_geometric_two.mul_left (A * ‖z‖ ^ 3)) ?_
    filter_upwards [eventually_ge_atTop K] with k hk
    exact hb k z (hK.le.trans (pow_le_pow_right₀ one_le_two hk))
  set R : ℝ := ‖z‖ + 1 with hR
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt R (one_lt_two (α := ℝ))
  have hunif : TendstoUniformlyOn (fun N x ↦ ∑ k ∈ Finset.range N, E k x)
      (fun x ↦ ∑' k, E k x) atTop (ball 0 R) := by
    refine tendstoUniformlyOn_tsum_nat_eventually
      (summable_geometric_two.mul_left (A * R ^ 3)) ?_
    filter_upwards [eventually_ge_atTop K] with k hk x hx
    rw [mem_ball_zero_iff] at hx
    refine (hb k x (hx.le.trans (hK.le.trans (pow_le_pow_right₀ one_le_two hk)))).trans ?_
    gcongr
  have hon := hunif.differentiableOn (.of_forall fun N ↦
    (Differentiable.fun_sum fun k _ ↦ hE k).differentiableOn) isOpen_ball
  exact hon.differentiableAt (isOpen_ball.mem_nhds (by simp [hR]))

/-- Every `x ≥ 0` is below a power of `2` that is at most `2 (1 + x)`. -/
private lemma exists_dyadic_scale {x : ℝ} (hx : 0 ≤ x) :
    ∃ j : ℕ, x ≤ 2 ^ j ∧ (2 : ℝ) ^ j ≤ 2 * (1 + x) := by
  have hex : ∃ j : ℕ, x ≤ 2 ^ j :=
    (pow_unbounded_of_one_lt x (one_lt_two (α := ℝ))).imp fun _ h ↦ h.le
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases h : Nat.find hex with _ | i
  · rw [pow_zero]
    linarith
  · have := Nat.find_min hex (show i < Nat.find hex by lia)
    rw [pow_succ]
    linarith [not_le.1 this]

/-- **Lemma 2.4**, for `θ = √-1 ∂∂̄φ`: the equation `√-1 ∂∂̄u = θ` has a solution
`u = φ - Re H` with
`|u(z)| ≤ C M (1 + |z|)² log (2 + |z|)`; the constant `C` depends only on `n`. -/
theorem exists_gauge_growth (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m M : ℝ) (φ : Cn n → ℝ), 0 ≤ M → IsWeight m M φ →
      ∃ H : Cn n → ℂ, Differentiable ℂ H ∧
        ∀ z, |φ z - (H z).re| ≤ C * M * (1 + ‖z‖) ^ 2 * Real.log (2 + ‖z‖) := by
  obtain ⟨Cg, hCg⟩ := exists_global_gauge n 1
  set C₁ : ℝ := max (Cg 2) 0
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  refine ⟨4408 * C₁ + 1, by positivity, fun m M φ hM hφ ↦ ?_⟩
  rcases hM.eq_or_lt with rfl | hM
  · obtain rfl := eq_zero_of_isWeight_zero hφ
    refine ⟨fun _ ↦ (φ 0 : ℂ), differentiable_const _, fun z ↦ ?_⟩
    simp [Subsingleton.elim z 0]
  -- gauges on the balls of radius `2 ^ (k + 1)`
  have hgauge : ∀ k : ℕ, ∃ H : Cn n → ℂ, Differentiable ℂ H ∧ (H 0).im = 0 ∧
      ∀ z ∈ ball (0 : Cn n) (2 * 2 ^ k), |φ z - (H z).re| ≤ M * C₁ * 4 ^ k := fun k ↦ by
    have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h4]
    refine exists_gauge_scale (fun m ψ hψ ↦ ?_) hM hφ (by positivity : (0 : ℝ) < 2 ^ k)
    obtain ⟨G, hG, hb⟩ := hCg m ψ hψ 0
    refine ⟨G, hG, fun z hz ↦ ?_⟩
    have h := (hb 2 z hz).trans (le_max_left _ 0)
    rwa [zero_add] at h
  choose Hk hHk hHim hHb using hgauge
  set D : ℕ → Cn n → ℂ := fun k z ↦ Hk (k + 1) z - Hk k z with hDdef
  set P : ℕ → Cn n → ℂ := fun k ↦ taylorTwo (D k)
  set E : ℕ → Cn n → ℂ := fun k z ↦ D k z - P k z
  have hDd : ∀ k, Differentiable ℂ (D k) := fun k ↦ (hHk (k + 1)).sub (hHk k)
  have hEd : ∀ k, Differentiable ℂ (E k) := fun k ↦ (hDd k).sub (differentiable_taylorTwo _)
  set A : ℝ := 11 * (5 * (M * C₁)) with hA
  have hA0 : 0 ≤ A := by positivity
  have hbounds : ∀ k z, ‖P k z‖ ≤ A * (2 ^ k + ‖z‖) ^ 2 ∧
      (‖z‖ ≤ 2 ^ k → ‖E k z‖ ≤ A * ‖z‖ ^ 3 * (1 / 2) ^ k) :=
    taylorTwo_gauge_sub_bounds hHk hHim hHb
  -- the series of the remainders converges locally uniformly
  obtain ⟨hEsum, hSd⟩ :=
    differentiable_tsum_of_norm_le_cube hEd hA0 fun k z ↦ (hbounds k z).2
  set S : Cn n → ℂ := fun z ↦ ∑' k, E k z
  refine ⟨fun z ↦ Hk 0 z + S z, (hHk 0).add hSd, fun z ↦ ?_⟩
  -- the scale of `z`
  obtain ⟨j, hzj, hj⟩ := exists_dyadic_scale (norm_nonneg z)
  have htel : Hk 0 z + ∑ k ∈ Finset.range j, D k z = Hk j z := by
    simp only [hDdef]
    rw [Finset.sum_range_sub (fun k ↦ Hk k z)]
    ring
  have hsplit : Hk 0 z + S z =
      Hk j z - ∑ k ∈ Finset.range j, P k z + ∑' k, E (k + j) z := by
    have h1 : S z = ∑ k ∈ Finset.range j, E k z + ∑' k, E (k + j) z :=
      ((hEsum z).sum_add_tsum_nat_add j).symm
    have h2 : ∑ k ∈ Finset.range j, E k z =
        ∑ k ∈ Finset.range j, D k z - ∑ k ∈ Finset.range j, P k z :=
      Finset.sum_sub_distrib _ _
    rw [h1, h2, ← htel]
    ring
  have hfirst : |φ z - (Hk j z).re| ≤ M * C₁ * 4 ^ j := by
    refine hHb j z ?_
    rw [mem_ball_zero_iff]
    have : (0 : ℝ) < 2 ^ j := by positivity
    linarith
  have h4 : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hP : ‖∑ k ∈ Finset.range j, P k z‖ ≤ j * (A * (4 * 4 ^ j)) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (A * (4 * 4 ^ j)) fun k hk ↦ ?_).trans_eq
      (by rw [Finset.card_range, nsmul_eq_mul])
    refine (hbounds k z).1.trans (mul_le_mul_of_nonneg_left ?_ hA0)
    have h1 : (2 : ℝ) ^ k ≤ 2 ^ j :=
      pow_le_pow_right₀ one_le_two (Finset.mem_range.1 hk).le
    refine (pow_le_pow_left₀ (by positivity) (add_le_add h1 hzj) 2).trans_eq ?_
    rw [h4]
    ring
  have hE : ‖∑' k, E (k + j) z‖ ≤ A * (2 * 4 ^ j) := by
    have hgeo := hasSum_geometric_two.mul_left (A * ‖z‖ ^ 3 * (1 / 2) ^ j)
    refine (tsum_of_norm_bounded hgeo fun k ↦ ?_).trans ?_
    · refine ((hbounds (k + j) z).2 (hzj.trans
        (pow_le_pow_right₀ one_le_two (Nat.le_add_left _ _)))).trans_eq ?_
      rw [pow_add]
      ring
    have h1 : ‖z‖ ^ 3 * (1 / 2) ^ j ≤ 4 ^ j := by
      rw [div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity), h4, ← pow_succ]
      exact pow_le_pow_left₀ (norm_nonneg _) hzj 3
    calc A * ‖z‖ ^ 3 * (1 / 2) ^ j * 2 = A * (2 * (‖z‖ ^ 3 * (1 / 2) ^ j)) := by ring
      _ ≤ A * (2 * 4 ^ j) := by gcongr
  have htotal : |φ z - (Hk 0 z + S z).re| ≤ M * C₁ * (4 ^ j * (111 + 220 * j)) := by
    have h1 : φ z - (Hk 0 z + S z).re =
        (φ z - (Hk j z).re) + (∑ k ∈ Finset.range j, P k z).re - (∑' k, E (k + j) z).re := by
      rw [hsplit, Complex.add_re, Complex.sub_re]
      ring
    rw [h1]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hfirst
      ((abs_re_le_norm _).trans hP))) ((abs_re_le_norm _).trans hE)).trans_eq ?_)
    rw [hA]
    ring
  refine htotal.trans ?_
  refine (mul_le_mul_of_nonneg_left (dyadic_count (norm_nonneg z) hj)
    (mul_nonneg hM.le hC₁0)).trans ?_
  have hL : 0 ≤ Real.log (2 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
  have h5 : 0 ≤ M * ((1 + ‖z‖) ^ 2 * Real.log (2 + ‖z‖)) :=
    mul_nonneg hM.le (mul_nonneg (sq_nonneg _) hL)
  linear_combination h5

/-- The densities do not depend on the gauge. -/
theorem density_gauge {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) {H : Cn n → ℂ}
    (hH : Differentiable ℂ H) (Λ : Set (Cn n)) :
    upperDensity (fun z ↦ φ z + (H z).re) Λ = upperDensity φ Λ ∧
      lowerDensity (fun z ↦ φ z + (H z).re) Λ = lowerDensity φ Λ := by
  have hmass : bergmanMass (fun z ↦ φ z + (H z).re) = bergmanMass φ := by
    funext z r
    refine lintegral_congr fun w ↦ congrArg ENNReal.ofReal ?_
    have hK := fockKernel_translate hφ 0 hH w w
    simp only [sub_zero] at hK
    have h1 : cexp (H w) * conj (cexp (H w)) = ((Real.exp (2 * (H w).re) : ℝ) : ℂ) := by
      rw [Complex.mul_conj', Complex.norm_exp, two_mul, Real.exp_add]
      push_cast
      ring
    rw [hK, h1, Complex.re_ofReal_mul, mul_right_comm, ← Real.exp_add,
      show 2 * (H w).re + -2 * (φ w + (H w).re) = -2 * φ w by ring, mul_comm]
  simp only [upperDensity, lowerDensity, hmass, and_self]

end SD
