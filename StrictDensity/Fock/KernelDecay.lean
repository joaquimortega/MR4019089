/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.KernelDecay.Lower

/-!
# Size of the reproducing kernel

The bounds (10) of the diagonal and the off-diagonal decay (11), with constants that depend only on
`n`, `m` and `M`, and an approximate reproducing formula for functions of moderate growth.

## Implementation notes

The estimates are proved first for smooth weights with pointwise bounds of the Levi form
(`KernelDecay.Smooth`: upper bound of the diagonal, decay, approximate reproducing formula;
`KernelDecay.Lower`: lower bound of the diagonal). The general case follows by approximating the
weight uniformly: the kernels converge pointwise (`norm_fockKernel_sub_sq_le`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

/-! ### Comparison of two close weights -/

/-- Uniformly close weights define the same space `A²`, with equivalent norms. -/
theorem memFock_two_of_abs_sub_le {φ ψ : Cn n → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {ε : ℝ} (h : ∀ z, |ψ z - φ z| ≤ ε) {f : Cn n → ℂ} (hf : MemFock φ 2 f) :
    MemFock ψ 2 f ∧ ∫ z, ‖f z‖ ^ 2 * Real.exp (-2 * ψ z) ≤
      Real.exp (2 * ε) * ∫ z, ‖f z‖ ^ 2 * Real.exp (-2 * φ z) := by
  obtain ⟨hfd, hfi⟩ := (memFock_two_iff hφ).1 hf
  have hle : ∀ z, ‖f z‖ ^ 2 * Real.exp (-2 * ψ z)
      ≤ Real.exp (2 * ε) * (‖f z‖ ^ 2 * Real.exp (-2 * φ z)) := fun z ↦ by
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    linarith [(abs_le.1 (h z)).1]
  have hψi : Integrable fun z ↦ ‖f z‖ ^ 2 * Real.exp (-2 * ψ z) :=
    (hfi.const_mul _).mono' ((hfd.continuous.norm.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul hψ))).aestronglyMeasurable
      (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hle z)
  refine ⟨(memFock_two_iff hψ).2 ⟨hfd, hψi⟩, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hψi (hfi.const_mul _) hle

private theorem re_fockKernel_self_le_exp_mul {m M : ℝ} {φ ψ : Cn n → ℝ} (hφ : IsWeight m M φ)
    (hψ : IsWeight m M ψ) {ε : ℝ} (h : ∀ z, |ψ z - φ z| ≤ ε) (w : Cn n) :
    (fockKernel φ w w).re ≤ Real.exp (2 * ε) * (fockKernel ψ w w).re := by
  obtain ⟨hm1, hm2⟩ := memFock_two_of_abs_sub_le hφ.continuous hψ.continuous h
    (memFock_fockKernel hφ w)
  have h1 := sq_norm_le_fockKernel hψ hm1 w
  rw [norm_fockKernel_self hφ] at h1
  rw [← re_fockKernel_self hφ] at hm2
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hm2 (re_fockKernel_self_nonneg hψ w))
  rcases (re_fockKernel_self_nonneg hφ w).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (Real.exp_nonneg _) (re_fockKernel_self_nonneg hψ w)
  exact le_of_mul_le_mul_right (by rw [← sq]; exact h2.trans_eq (by ring)) h0

/-- The kernels of two uniformly close weights are close. -/
theorem norm_fockKernel_sub_sq_le {m M : ℝ} {φ ψ : Cn n → ℝ} (hφ : IsWeight m M φ)
    (hψ : IsWeight m M ψ)
    {ε : ℝ} (h : ∀ z, |ψ z - φ z| ≤ ε) (z w : Cn n) :
    ‖fockKernel ψ z w - fockKernel φ z w‖ ^ 2 ≤
      (fockKernel φ z z).re * ((fockKernel φ w w).re *
        (Real.exp (4 * ε) - 2 * Real.exp (-2 * ε) + 1)) := by
  have h' : ∀ z, |φ z - ψ z| ≤ ε := fun z ↦ by rw [abs_sub_comm]; exact h z
  set N := (fockKernel φ w w).re
  set N' := (fockKernel ψ w w).re with hN'
  have hNN' : N ≤ Real.exp (2 * ε) * N' := re_fockKernel_self_le_exp_mul hφ hψ h w
  have hN'N : N' ≤ Real.exp (2 * ε) * N := re_fockKernel_self_le_exp_mul hψ hφ h' w
  obtain ⟨hK', hK'i⟩ := memFock_two_of_abs_sub_le hψ.continuous hφ.continuous h'
    (memFock_fockKernel hψ w)
  rw [← re_fockKernel_self hψ] at hK'i
  set a : Cn n → ℂ := fun x ↦ fockKernel ψ x w
  set b : Cn n → ℂ := fun x ↦ fockKernel φ x w
  have hai := ((memFock_two_iff hφ.continuous).1 hK').2
  have hbi : Integrable fun x ↦ ‖b x‖ ^ 2 * Real.exp (-2 * φ x) := integrable_sq_fockKernel hφ w
  have had : Differentiable ℂ a := differentiable_fockKernel hψ w
  have hbd : Differentiable ℂ b := differentiable_fockKernel hφ w
  have hec : Continuous fun x ↦ Real.exp (-2 * φ x) :=
    Real.continuous_exp.comp (continuous_const.mul hφ.continuous)
  set c : Cn n → ℂ := fun x ↦ a x * conj (b x) * (Real.exp (-2 * φ x) : ℂ) with hc
  have hci : Integrable c := by
    refine (hai.add hbi).mono' (((had.continuous.mul (continuous_conj.comp hbd.continuous)).mul
      (continuous_ofReal.comp hec)).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    rw [hc, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (Real.exp_nonneg _)]
    simp only [Pi.add_apply]
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    nlinarith [sq_nonneg (‖a x‖ - ‖b x‖), norm_nonneg (a x), norm_nonneg (b x)]
  have hcint : ∫ x, c x = (N' : ℂ) := by
    have h1 := (isReproducingKernel_fockKernel hφ).reproduces a hK' w
    have h2 : fockKernel ψ w w = (N' : ℂ) := by
      rw [hN', re_fockKernel_self hψ, fockKernel_self hψ]
    exact h1.symm.trans h2
  have hpt : ∀ x, ‖(a - b) x‖ ^ 2 * Real.exp (-2 * φ x)
      = ‖a x‖ ^ 2 * Real.exp (-2 * φ x) + ‖b x‖ ^ 2 * Real.exp (-2 * φ x) - 2 * (c x).re :=
    fun x ↦ by
      rw [hc, Pi.sub_apply, re_mul_ofReal, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
        normSq_sub]
      ring
  have hcre : Integrable fun x ↦ 2 * (c x).re := hci.re.const_mul 2
  have hsum : Integrable fun x ↦
      ‖a x‖ ^ 2 * Real.exp (-2 * φ x) + ‖b x‖ ^ 2 * Real.exp (-2 * φ x) := hai.add hbi
  have hdi : Integrable fun x ↦ ‖(a - b) x‖ ^ 2 * Real.exp (-2 * φ x) := by
    simp only [hpt]
    exact hsum.sub hcre
  have hd : ∫ x, ‖(a - b) x‖ ^ 2 * Real.exp (-2 * φ x)
      ≤ N * (Real.exp (4 * ε) - 2 * Real.exp (-2 * ε) + 1) := by
    have hre : ∫ x, (c x).re = N' := by
      have h1 : ∫ x, (c x).re = (∫ x, c x).re := integral_re hci
      rw [h1, hcint, ofReal_re]
    have hbN : ∫ x, ‖b x‖ ^ 2 * Real.exp (-2 * φ x) = N := (re_fockKernel_self hφ w).symm
    simp only [hpt]
    rw [integral_sub hsum hcre, integral_add hai hbi, integral_const_mul, hre, hbN]
    have h1 : ∫ x, ‖a x‖ ^ 2 * Real.exp (-2 * φ x) ≤ Real.exp (4 * ε) * N := by
      refine hK'i.trans ((mul_le_mul_of_nonneg_left hN'N (Real.exp_nonneg _)).trans_eq ?_)
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
    have h2 : Real.exp (-2 * ε) * N ≤ N' := by
      refine (mul_le_mul_of_nonneg_left hNN' (Real.exp_nonneg _)).trans_eq ?_
      rw [← mul_assoc, ← Real.exp_add, show -2 * ε + 2 * ε = 0 by ring, Real.exp_zero, one_mul]
    linarith
  refine (sq_norm_le_fockKernel hφ
    ((memFock_two_iff hφ.continuous).2 ⟨had.sub hbd, hdi⟩) z).trans ?_
  exact mul_le_mul_of_nonneg_left hd (re_fockKernel_self_nonneg hφ z)

/-- A weight is the uniform limit of smooth weights whose kernels converge to its kernel. -/
theorem exists_smooth_approx {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) :
    ∃ (ψ : ℕ → Cn n → ℝ) (ε : ℕ → ℝ), (∀ j, IsSmoothWeight m M (ψ j)) ∧ (∀ j, ε j ≤ 1) ∧
      Tendsto ε atTop (𝓝 0) ∧ (∀ j z, |ψ j z - φ z| ≤ ε j) ∧
      (∀ z, Tendsto (fun j ↦ ψ j z) atTop (𝓝 (φ z))) ∧
      ∀ z w, Tendsto (fun j ↦ fockKernel (ψ j) z w) atTop (𝓝 (fockKernel φ z w)) := by
  set ε : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  have hε0 : ∀ j, 0 < ε j := fun j ↦ Nat.one_div_pos_of_nat
  have hε1 : ∀ j, ε j ≤ 1 := fun j ↦
    (div_le_one (Nat.cast_add_one_pos j)).2 (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose ψ hψs hψw hψl hψc using fun j ↦ exists_smooth_weight hφ (hε0 j)
  refine ⟨ψ, ε, fun j ↦ ⟨hψs j, hψw j, hψl j⟩, hε1, hεt, hψc, fun z ↦ ?_, fun z w ↦ ?_⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ ?_) hεt)
    exact hψc j z
  set B : ℕ → ℝ := fun j ↦ (fockKernel φ z z).re * ((fockKernel φ w w).re *
    (Real.exp (4 * ε j) - 2 * Real.exp (-2 * ε j) + 1))
  have hB : Tendsto B atTop (𝓝 0) := by
    have hc : Continuous fun e : ℝ ↦ (fockKernel φ z z).re * ((fockKernel φ w w).re *
        (Real.exp (4 * e) - 2 * Real.exp (-2 * e) + 1)) := by fun_prop
    refine (hc.tendsto' 0 0 ?_).comp hεt
    rw [mul_zero, mul_zero, Real.exp_zero]
    ring
  have hsq : Tendsto (fun j ↦ ‖fockKernel (ψ j) z w - fockKernel φ z w‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun j ↦ norm_fockKernel_sub_sq_le hφ (hψw j) (hψc j) z w) hB
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h := hsq.sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h

/-! ### The estimates -/

/-- Formulas (10) and (11). -/
theorem exists_kernel_bounds (n : ℕ) {m : ℝ} (hm : 0 < m) (M : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ φ : Cn n → ℝ, IsWeight m M φ →
      (∀ z, c ≤ (fockKernel φ z z).re * Real.exp (-2 * φ z)) ∧
      ∀ z w, ‖fockKernel φ z w‖ * Real.exp (-φ z - φ w) ≤ C * Real.exp (-c * ‖z - w‖) := by
  obtain ⟨c₁, hc₁, hlow⟩ := exists_diagonal_ge_smooth n hm M
  obtain ⟨c₂, C, hc₂, hC, hdec⟩ := exists_decay_smooth n hm M
  refine ⟨min c₁ c₂, C, lt_min hc₁ hc₂, hC, fun φ hφ ↦ ?_⟩
  obtain ⟨ψ, -, hψ, -, -, -, hψt, hKt⟩ := exists_smooth_approx hφ
  refine ⟨fun z ↦ (min_le_left _ _).trans ?_, fun z w ↦ ?_⟩
  · exact ge_of_tendsto' (((continuous_re.tendsto _).comp (hKt z z)).mul
      (((hψt z).const_mul (-2)).rexp)) fun j ↦ hlow _ (hψ j) z
  have h : ‖fockKernel φ z w‖ * Real.exp (-φ z - φ w) ≤ C * Real.exp (-c₂ * ‖z - w‖) :=
    le_of_tendsto' ((hKt z w).norm.mul (((hψt z).neg.sub (hψt w)).rexp))
      fun j ↦ hdec _ (hψ j) z w
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le)
  exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (norm_nonneg _)

/-- The reproducing formula on a ball of radius `R` has an error `O(e^{-cR})`. -/
theorem exists_approx_reproducing (n : ℕ) {m : ℝ} (hm : 0 < m) (M : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ φ : Cn n → ℝ, IsWeight m M φ → ∀ f : Cn n → ℂ,
      Differentiable ℂ f → ∀ (w : Cn n) (R S : ℝ), 2 ≤ R →
      (∀ z ∈ ball w R, ‖f z‖ * Real.exp (-φ z) ≤ S) →
        ‖f w - ∫ z in ball w R, f z * conj (fockKernel φ z w) * (Real.exp (-2 * φ z) : ℂ)‖ *
          Real.exp (-φ w) ≤ C * S * Real.exp (-c * R) := by
  obtain ⟨c, C, hc, hC, happ⟩ := exists_approx_smooth n hm M
  obtain ⟨c₂, C₂, hc₂, hC₂, hdec⟩ := exists_decay_smooth n hm M
  refine ⟨c, C, hc, hC, fun φ hφ f hf w R S hR hS ↦ ?_⟩
  obtain ⟨ψ, ε, hψ, hε1, hεt, hψε, hψt, hKt⟩ := exists_smooth_approx hφ
  have hψ1 : ∀ j z, |ψ j z - φ z| ≤ 1 := fun j z ↦ (hψε j z).trans (hε1 j)
  set G : (Cn n → ℝ) → (Cn n → Cn n → ℂ) → Cn n → ℂ :=
    fun θ K z ↦ f z * conj (K z w) * (Real.exp (-2 * θ z) : ℂ) with hG
  have hGc : ∀ j, Continuous (G (ψ j) (fockKernel (ψ j))) := fun j ↦
    (hf.continuous.mul (continuous_conj.comp
      (differentiable_fockKernel (hψ j).isWeight w).continuous)).mul
      (continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (hψ j).contDiff.continuous)))
  -- dominated convergence on the ball
  have hlim : Tendsto (fun j ↦ ∫ z in ball w R, G (ψ j) (fockKernel (ψ j)) z) atTop
      (𝓝 (∫ z in ball w R, G φ (fockKernel φ) z)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ ‖f z‖ * (C₂ * Real.exp (φ w - φ z + 2)))
      (fun j ↦ (hGc j).aestronglyMeasurable) ?_ (fun j ↦ .of_forall fun z ↦ ?_)
      (.of_forall fun z ↦ ?_)
    · have hc' : Continuous fun z ↦ ‖f z‖ * (C₂ * Real.exp (φ w - φ z + 2)) :=
        hf.continuous.norm.mul (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_const.sub hφ.continuous).add continuous_const)))
      exact (hc'.continuousOn.integrableOn_compact (isCompact_closedBall w R)).mono_set
        ball_subset_closedBall
    · have h1 : ‖fockKernel (ψ j) z w‖ * Real.exp (-ψ j z - ψ j w) ≤ C₂ :=
        (hdec _ (hψ j) z w).trans (mul_le_of_le_one_right hC₂.le (Real.exp_le_one_iff.2
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hc₂.le) (norm_nonneg _))))
      have h2 : Real.exp (-2 * ψ j z)
          = Real.exp (-ψ j z - ψ j w) * Real.exp (ψ j w - ψ j z) := by
        rw [← Real.exp_add]; ring_nf
      have h3 : Real.exp (ψ j w - ψ j z) ≤ Real.exp (φ w - φ z + 2) :=
        Real.exp_le_exp.2 (by linarith [(abs_le.1 (hψ1 j w)).2, (abs_le.1 (hψ1 j z)).1])
      simp only [hG]
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (Real.exp_nonneg _),
        mul_assoc, h2, ← mul_assoc ‖fockKernel (ψ j) z w‖]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h3 (Real.exp_nonneg _) hC₂.le)
        (norm_nonneg _)
    · exact (tendsto_const_nhds.mul ((continuous_conj.tendsto _).comp (hKt z w))).mul
        ((continuous_ofReal.tendsto _).comp ((hψt z).const_mul (-2)).rexp)
  -- the inequality for the smooth weights
  have hj : ∀ j, ‖f w - ∫ z in ball w R, G (ψ j) (fockKernel (ψ j)) z‖ * Real.exp (-ψ j w)
      ≤ C * (S * Real.exp (ε j)) * Real.exp (-c * R) := fun j ↦ by
    refine happ (ψ j) (hψ j) f hf w R _ hR fun z hz ↦ ?_
    have h1 : Real.exp (-ψ j z) ≤ Real.exp (-φ z) * Real.exp (ε j) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hψε j z)).1])
    refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hS z hz) (Real.exp_nonneg _)
  have h1 : Tendsto (fun j ↦ C * (S * Real.exp (ε j)) * Real.exp (-c * R)) atTop
      (𝓝 (C * S * Real.exp (-c * R))) := by
    have h2 := ((hεt.rexp.const_mul S).const_mul C).mul_const (Real.exp (-c * R))
    rwa [Real.exp_zero, mul_one] at h2
  exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds.sub hlim).norm.mul (hψt w).neg.rexp) h1 hj

/-- `|f| e^{-φ}` is bounded for `f ∈ A^p_φ`. -/
theorem exists_bound_of_memFock {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) {p : ℝ≥0∞}
    (hp : 1 ≤ p)
    {f : Cn n → ℂ} (hf : MemFock φ p f) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ z, ‖f z‖ * Real.exp (-φ z) ≤ S := by
  obtain ⟨C, hC⟩ := exists_le_fockNorm n M hp
  refine ⟨(C * fockNorm φ p f).toReal, ENNReal.toReal_nonneg, fun z ↦ ?_⟩
  exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2).ne).1
    (hC m φ hφ f hf.1 z)

/-- `e^{-c‖z - w‖}` is integrable. -/
theorem integrable_exp_neg_mul_norm_sub {c : ℝ} (hc : 0 < c) (w : Cn n) :
    Integrable fun z : Cn n ↦ Real.exp (-c * ‖z - w‖) := by
  set N := Module.finrank ℝ (Cn n) + 1
  have h0 : Integrable fun x : Cn n ↦ Real.exp (-c * ‖x‖) := by
    have h1 := integrable_one_add_norm (E := Cn n) (μ := volume) (r := (N : ℝ))
      (by exact_mod_cast Nat.lt_succ_self _)
    refine (h1.const_mul (N.factorial * Real.exp c / c ^ N)).mono'
      (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.rpow_neg (by positivity),
      Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    have h2 := Real.pow_div_factorial_le_exp (c * (1 + ‖x‖)) (by positivity) N
    rw [div_le_iff₀ (by positivity), mul_pow] at h2
    have h3 : Real.exp (-c * ‖x‖) * Real.exp (c * (1 + ‖x‖)) = Real.exp c := by
      rw [← Real.exp_add]; ring_nf
    calc Real.exp (-c * ‖x‖) * (1 + ‖x‖) ^ N * c ^ N
        = Real.exp (-c * ‖x‖) * (c ^ N * (1 + ‖x‖) ^ N) := by ring
      _ ≤ Real.exp (-c * ‖x‖) * (Real.exp (c * (1 + ‖x‖)) * N.factorial) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
      _ = N.factorial * Real.exp c := by rw [← mul_assoc, h3, mul_comm]
  exact h0.comp_sub_right w

/-- The kernel reproduces the functions of `A^p_φ` for all `p`. -/
theorem MemFock.reproduces {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : Cn n → ℂ} (hf : MemFock φ p f) (w : Cn n) :
    f w = ∫ z, f z * conj (fockKernel φ z w) * (Real.exp (-2 * φ z) : ℂ) := by
  obtain ⟨S, hS0, hS⟩ := exists_bound_of_memFock hφ hp hf
  obtain ⟨c, C, hc, -, happ⟩ := exists_approx_reproducing n hφ.pos M
  obtain ⟨c₂, C₂, hc₂, -, hdec⟩ := exists_kernel_bounds n hφ.pos M
  set G : Cn n → ℂ :=
    fun z ↦ f z * conj (fockKernel φ z w) * (Real.exp (-2 * φ z) : ℂ) with hG
  have hGc : Continuous G := (hf.1.continuous.mul (continuous_conj.comp
    (differentiable_fockKernel hφ w).continuous)).mul
    (continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hφ.continuous)))
  have hGi : Integrable G := by
    refine ((integrable_exp_neg_mul_norm_sub hc₂ w).const_mul (S * C₂ * Real.exp (φ w))).mono'
      hGc.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    have h1 : ‖G z‖ = (‖f z‖ * Real.exp (-φ z))
        * (‖fockKernel φ z w‖ * Real.exp (-φ z - φ w)) * Real.exp (φ w) := by
      have h2 : Real.exp (-2 * φ z)
          = Real.exp (-φ z) * Real.exp (-φ z - φ w) * Real.exp (φ w) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      simp only [hG]
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (Real.exp_nonneg _), h2]
      ring
    rw [h1]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (hS z) ((hdec φ hφ).2 z w) (by positivity) hS0)
      (Real.exp_nonneg _)).trans_eq (by ring)
  have hmono : Monotone fun k : ℕ ↦ ball w (k : ℝ) := fun a b hab ↦
    ball_subset_ball (Nat.cast_le.2 hab)
  have hU : ⋃ k : ℕ, ball w (k : ℝ) = univ := iUnion_eq_univ_iff.2 fun x ↦
    let ⟨k, hk⟩ := exists_nat_gt (dist x w)
    ⟨k, hk⟩
  have h1 : Tendsto (fun k : ℕ ↦ ∫ z in ball w (k : ℝ), G z) atTop (𝓝 (∫ z, G z)) := by
    have h := tendsto_setIntegral_of_monotone (μ := volume) (f := G)
      (fun k : ℕ ↦ measurableSet_ball (x := w) (ε := (k : ℝ))) hmono
      (by rw [hU]; exact hGi.integrableOn)
    rwa [hU, setIntegral_univ] at h
  have h2 : Tendsto (fun k : ℕ ↦ C * S * Real.exp (-c * k) * Real.exp (φ w)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun k : ℕ ↦ Real.exp (-c * k)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hc))
    have h4 := (h3.const_mul (C * S)).mul_const (Real.exp (φ w))
    rwa [mul_zero, zero_mul] at h4
  have h3 : Tendsto (fun k : ℕ ↦ f w - ∫ z in ball w (k : ℝ), G z) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop 2] with k hk
    have h := happ φ hφ f hf.1 w k S (by exact_mod_cast hk) fun z _ ↦ hS z
    have h4 := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (φ w))
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h4
  exact sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.sub h1) h3)

/-- `A^p_φ ⊆ A^q_φ` for `p ≤ q`. -/
theorem MemFock.mono {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpq : p ≤ q) {f : Cn n → ℂ} (hf : MemFock φ p f) : MemFock φ q f := by
  obtain ⟨S, -, hS⟩ := exists_bound_of_memFock hφ hp hf
  refine ⟨hf.1, ?_⟩
  rcases eq_or_ne q ∞ with hq | hq
  · rw [fockNorm, ite_eq_left hq]
    exact (iSup_le fun z ↦ ENNReal.ofReal_le_ofReal (hS z)).trans_lt ENNReal.ofReal_lt_top
  have hp' : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  have hp0 : p ≠ 0 := (one_pos.trans_le hp).ne'
  have hq0 : q ≠ 0 := (one_pos.trans_le (hp.trans hpq)).ne'
  have hfp := hf.2
  have hm : AEStronglyMeasurable (fun z ↦ ‖f z‖ * Real.exp (-φ z)) volume :=
    (hf.1.continuous.norm.mul
      (Real.continuous_exp.comp hφ.continuous.neg)).aestronglyMeasurable
  rw [fockNorm, ite_eq_right hp', eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp' hm] at hfp
  rw [fockNorm, ite_eq_right hq, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 hq hm]
  have hpq' : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
  have hle : ∀ z, ‖‖f z‖ * Real.exp (-φ z)‖ₑ ^ q.toReal ≤
      ENNReal.ofReal S ^ (q.toReal - p.toReal) * ‖‖f z‖ * Real.exp (-φ z)‖ₑ ^ p.toReal :=
    fun z ↦ by
      have h1 : ‖‖f z‖ * Real.exp (-φ z)‖ₑ ≤ ENNReal.ofReal S := by
        rw [Real.eNorm_of_nonneg (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hS z)
      conv_lhs => rw [← sub_add_cancel q.toReal p.toReal,
        ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hpq') ENNReal.toReal_nonneg]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow h1 (sub_nonneg.2 hpq')) _
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_const_mul' _ _
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hpq') ENNReal.ofReal_ne_top)]
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hpq') ENNReal.ofReal_ne_top) hfp

end SD
