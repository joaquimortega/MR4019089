/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.KernelDecay.Smooth

/-!
# The lower bound of the diagonal of the kernel, for smooth weights

Hörmander's theorem with the singular weight `2φ - m|z - w|² + (n+1) log(|z - w|² + t²)` gives a
function of `A²_φ` with norm bounded from above and value at `w` bounded from below.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate ContDiff

@[expose] public noncomputable section

namespace SD

open FH TauCeti

variable {n : ℕ}

/-- `log(|z - a|² + t²)` is plurisubharmonic. -/
theorem levi_log_norm_sq_add_nonneg (a : Cn n) {t : ℝ} (ht : 0 < t) (z v : Cn n) :
    0 ≤ levi (fun x ↦ Real.log (‖x - a‖ ^ 2 + t ^ 2)) z v := by
  set q : Cn n → ℝ := fun x ↦ ‖x - a‖ ^ 2 + t ^ 2 with hq
  have hq0 : 0 < q z := add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos ht 2)
  have hqc : ContDiffAt ℝ 2 q z :=
    ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ).add contDiffAt_const
  have hlog : ContDiffAt ℝ 2 Real.log (q z) := Real.contDiffAt_log.2 hq0.ne'
  have hlq : levi q z v = ‖v‖ ^ 2 := by
    have h1 : ContDiffAt ℝ 2 (fun x : Cn n ↦ ‖x - a‖ ^ 2) z :=
      (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
    have h2 : levi (fun _ : Cn n ↦ t ^ 2) z v = 0 := by
      simp [levi]
    rw [hq, levi_add h1 contDiffAt_const, levi_norm_sub_sq, h2, add_zero]
  have hd : fderiv ℝ q z = 2 • innerSL ℝ (z - a) :=
    ((((hasFDerivAt_id (𝕜 := ℝ) z).sub_const a).norm_sq).add_const (t ^ 2)).fderiv
  have h2 : iteratedDeriv 2 Real.log (q z) = -((q z) ^ 2)⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_log', deriv_inv]
  set r₁ : ℝ := inner ℝ (z - a) v
  set r₂ : ℝ := inner ℝ (z - a) (I • v) with hr₂
  have hr : r₁ ^ 2 + r₂ ^ 2 ≤ q z * ‖v‖ ^ 2 := by
    have hre : ∀ x y : Cn n, (inner ℝ x y : ℝ) = (inner ℂ x y).re := fun x y ↦ by
      rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
      exact (re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
        (𝕜 := ℂ) x y).symm
    have h1 : r₁ = (inner ℂ (z - a) v).re := hre _ _
    have h3 : r₂ = -(inner ℂ (z - a) v).im := by
      rw [hr₂, hre, inner_smul_right]
      simp
    have h4 : r₁ ^ 2 + r₂ ^ 2 = ‖inner ℂ (z - a) v‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, h1, h3]
      ring
    rw [h4]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg t)) (sq_nonneg _)
  have hext : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ q z) v
      = ((2 * r₁ : ℝ) : ℂ) - I * ((2 * r₂ : ℝ) : ℂ) := by
    have he : ∀ y, (2 • innerSL ℝ (z - a)) y = 2 * inner ℝ (z - a) y := fun y ↦ by
      rw [smul_apply, innerSL_apply_apply, two_smul, two_mul]
    rw [StrongDual.extendRCLike_apply, hd, he, he]
    rfl
  have key : levi (fun x ↦ Real.log (q x)) z v
      = (q z)⁻¹ * ‖v‖ ^ 2 - ((q z) ^ 2)⁻¹ * (r₁ ^ 2 + r₂ ^ 2) := by
    rw [levi_eq_re_leviForm, show (fun x ↦ Real.log (q x)) = Real.log ∘ q from rfl,
      TauCeti.leviForm_scalar_comp_apply hlog hqc, h2, Real.deriv_log,
      show TauCeti.leviForm q z v v = ((‖v‖ ^ 2 : ℝ) : ℂ) by
        rw [TauCeti.leviForm_apply_self hqc, ← hlq, levi_eq_re_leviForm,
          TauCeti.leviForm_apply_self hqc, ofReal_re], hext]
    have h3 : conj (((2 * r₁ : ℝ) : ℂ) - I * ((2 * r₂ : ℝ) : ℂ))
        * (((2 * r₁ : ℝ) : ℂ) - I * ((2 * r₂ : ℝ) : ℂ))
        = ((4 * (r₁ ^ 2 + r₂ ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_apply]
      congr 1
      simp
      ring
    rw [h3, show (4 : ℂ)⁻¹ * ((4 * (r₁ ^ 2 + r₂ ^ 2) : ℝ) : ℂ) = ((r₁ ^ 2 + r₂ ^ 2 : ℝ) : ℂ) by
      push_cast; ring]
    rw [← ofReal_mul, ← ofReal_mul, ← ofReal_add, ofReal_re]
    ring
  change 0 ≤ levi (fun x ↦ Real.log (q x)) z v
  rw [key, sub_nonneg]
  refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq ?_
  field_simp

/-- A circled cut-off dilated by the factor `t`. -/
theorem isCircledKernel_dilate {k : Cn n → ℝ} {r₁ r₂ : ℝ} (hk : IsCutoff r₁ r₂ k) {t : ℝ}
    (ht : 0 < t) : IsCircledKernel (t * r₂) fun ζ ↦ k (t⁻¹ • ζ) := by
  have hc : Continuous k := hk.isTest.contDiff.continuous
  refine ⟨hc.comp (continuous_const_smul _), fun ζ ↦ (hk.mem_Icc _).1,
    hk.isTest.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero ht.ne')),
    fun ζ hζ ↦ ?_, fun c hc ζ ↦ ?_⟩
  · have h1 : t⁻¹ • ζ ∈ tsupport k :=
      tsupport_comp_subset_preimage k (continuous_const_smul t⁻¹) hζ
    have h2 := mem_ball_zero_iff.1 (hk.isTest.tsupport_subset h1)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_lt_iff₀ ht] at h2
    exact mem_ball_zero_iff.2 h2
  · rw [smul_comm, hk.circled c hc]

private theorem exp_mul_sq_bound {m : ℝ} (hm : 0 < m) (n : ℕ) {r t : ℝ} (ht : t ^ 2 ≤ 1) :
    min 1 (m / (n + 1)) ^ (n + 1) * (r ^ 2 + t ^ 2) ^ (n + 1) ≤ Real.exp (m * r ^ 2) := by
  set a : ℝ := min 1 (m / (n + 1))
  have : 0 < a := lt_min one_pos (by positivity)
  have h1 : a * (r ^ 2 + t ^ 2) ≤ Real.exp (m * r ^ 2 / (n + 1)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h2 : a * r ^ 2 ≤ m / (n + 1) * r ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have h3 : a * t ^ 2 ≤ 1 :=
      (mul_le_mul (min_le_left _ _) ht (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [mul_add, mul_div_right_comm]
    exact add_le_add h2 h3
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) h1 (n + 1)).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  push_cast
  field_simp

/-- A continuous nonnegative function that is at most `C` on the closed unit ball around `w` and
vanishes outside is integrable, with integral at most `C` times the volume of the unit ball. -/
private lemma integrable_and_integral_le_of_le_indicator {g : Cn n → ℝ} (hg : Continuous g)
    (hg0 : ∀ x, 0 ≤ g x) {w : Cn n} {C : ℝ}
    (h : ∀ x, g x ≤ (closedBall w 1).indicator (fun _ ↦ C) x) :
    Integrable g ∧ ∫ x, g x ≤ C * volume.real (closedBall (0 : Cn n) 1) := by
  have hC : Integrable ((closedBall w 1).indicator fun _ : Cn n ↦ C) :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hi : Integrable g := hC.mono' hg.aestronglyMeasurable (.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (hg0 x)]
    exact h x)
  refine ⟨hi, (integral_mono hi hC h).trans_eq ?_⟩
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm,
    Measure.addHaar_real_closedBall_center]

/-- The singular weight `2φ - m ‖x - w‖² + (n + 1) log (‖x - w‖² + t²)`. -/
private def singularWeight (φ : Cn n → ℝ) (m : ℝ) (w : Cn n) (t : ℝ) (x : Cn n) : ℝ :=
  (2 * φ x + (-m) * ‖x - w‖ ^ 2) + (n + 1) * Real.log (‖x - w‖ ^ 2 + t ^ 2)

/-- The singular weight is smooth and its Levi form is at least `m`. -/
private lemma contDiff_and_levi_singularWeight {m M : ℝ} {φ : Cn n → ℝ}
    (hφ : IsSmoothWeight m M φ) (w : Cn n) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (singularWeight φ m w t) ∧
      ∀ z v, m * ‖v‖ ^ 2 ≤ levi (singularWeight φ m w t) z v := by
  set q : Cn n → ℝ := fun x ↦ ‖x - w‖ ^ 2 + t ^ 2
  have hq0 : ∀ x, 0 < q x := fun x ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos ht 2)
  have hqs : ContDiff ℝ ∞ q :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const
  have hlogs : ContDiff ℝ ∞ fun x ↦ Real.log (q x) := hqs.log fun x ↦ (hq0 x).ne'
  have h2φ : ContDiff ℝ ∞ fun x ↦ 2 * φ x + (-m) * ‖x - w‖ ^ 2 :=
    (contDiff_const.mul hφ.contDiff).add
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))
  have hΦ : singularWeight φ m w t =
      fun x ↦ (2 * φ x + (-m) * ‖x - w‖ ^ 2) + (n + 1) * Real.log (q x) := rfl
  rw [hΦ]
  refine ⟨h2φ.add (contDiff_const.mul hlogs), fun z v ↦ ?_⟩
  have h1 : ContDiffAt ℝ 2 (fun x ↦ 2 * φ x) z :=
    (contDiff_infty.1 (contDiff_const.mul hφ.contDiff) 2).contDiffAt
  have h3 : ContDiffAt ℝ 2 (fun x ↦ Real.log (q x)) z := (contDiff_infty.1 hlogs 2).contDiffAt
  rw [levi_add (contDiff_infty.1 h2φ 2).contDiffAt (contDiffAt_const.mul h3),
    levi_add_const_mul_norm_sub_sq h1,
    levi_const_mul 2 (contDiff_infty.1 hφ.contDiff 2).contDiffAt, levi_const_mul _ h3]
  have h4 : 0 ≤ (n + 1 : ℝ) * levi (fun x ↦ Real.log (q x)) z v :=
    mul_nonneg (by positivity) (levi_log_norm_sq_add_nonneg w ht z v)
  linarith [(hφ.levi_mem z v).1]

private lemma exp_neg_singularWeight_mul (φ : Cn n → ℝ) (m : ℝ) (w : Cn n) {t : ℝ} (ht : 0 < t)
    (x : Cn n) :
    Real.exp (-singularWeight φ m w t x) * (‖x - w‖ ^ 2 + t ^ 2) ^ (n + 1)
      = Real.exp (-φ x) ^ 2 * Real.exp (m * ‖x - w‖ ^ 2) := by
  have hq0 : 0 < ‖x - w‖ ^ 2 + t ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos ht 2)
  have h1 : (‖x - w‖ ^ 2 + t ^ 2) ^ (n + 1)
      = Real.exp ((n + 1) * Real.log (‖x - w‖ ^ 2 + t ^ 2)) := by
    rw [← Nat.cast_add_one, Real.exp_natCast_mul, Real.exp_log hq0]
  rw [h1, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, singularWeight]
  congr 1
  push_cast
  ring

/-- A function that is holomorphic near `w` and bounded in `L²` of the singular weight is `O(t)`
at `w`. -/
private lemma sq_norm_mul_exp_le_of_singularWeight {m M A t : ℝ} {φ : Cn n → ℝ}
    (hφ : IsSmoothWeight m M φ) (hm : 0 < m) {k : Cn n → ℝ} (hk : IsCutoff (1 / 2) 1 k)
    (w : Cn n) (ht0 : 0 < t) (ht1 : t ^ 2 ≤ 1) {u : Cn n → ℂ}
    (hu : DifferentiableOn ℂ u (ball w t))
    (hui : Integrable fun x ↦ ‖u x‖ ^ 2 * Real.exp (-singularWeight φ m w t x))
    (huA : ∫ x, ‖u x‖ ^ 2 * Real.exp (-singularWeight φ m w t x) ≤ A) :
    (‖u w‖ * Real.exp (-φ w)) ^ 2 ≤
      Real.exp (2 * max M 0) * 2 ^ (n + 1) * A / (∫ ζ, k ζ) * t ^ 2 := by
  set Φ : Cn n → ℝ := singularWeight φ m w t
  set q : Cn n → ℝ := fun x ↦ ‖x - w‖ ^ 2 + t ^ 2 with hq
  have hq0 : ∀ x, 0 < q x := fun x ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos ht0 2)
  have hΦexp : ∀ x, Real.exp (-Φ x) * q x ^ (n + 1)
      = Real.exp (-φ x) ^ 2 * Real.exp (m * ‖x - w‖ ^ 2) :=
    exp_neg_singularWeight_mul φ m w ht0
  have : 0 ≤ A := (integral_nonneg fun x ↦ by positivity).trans huA
  set K₀ : ℝ := ∫ ζ, k ζ
  have hK₀0 : 0 < K₀ := hk.integral_pos (by norm_num)
  set M' : ℝ := max M 0
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hkt : IsCircledKernel t fun ζ ↦ k (t⁻¹ • ζ) := by
    simpa only [mul_one] using isCircledKernel_dilate hk ht0
  have hsub := weighted_submean (M := M') (p := 2) hM'0 two_pos hkt hu
    (contDiff_infty.1 hφ.contDiff 2).contDiffOn fun x _ v ↦ (hφ.levi_mem x v).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  simp only [Real.rpow_two] at hsub
  set d := Module.finrank ℝ (Cn n) with hd
  have hdn : d = 2 * n := by
    rw [hd, finrank_real_of_complex, finrank_euclideanSpace_fin]
  have hkint : ∫ ζ : Cn n, k (t⁻¹ • ζ) = t ^ d * K₀ :=
    Measure.integral_comp_inv_smul_of_nonneg volume k ht0.le
  have hrhs : ∫ ζ, k (t⁻¹ • ζ) * (‖u (w + ζ)‖ * Real.exp (-φ (w + ζ))) ^ 2
      ≤ (2 * t ^ 2) ^ (n + 1) * A := by
    have h1 : ∀ ζ, k (t⁻¹ • ζ) * (‖u (w + ζ)‖ * Real.exp (-φ (w + ζ))) ^ 2
        ≤ (2 * t ^ 2) ^ (n + 1)
            * (‖u (w + ζ)‖ ^ 2 * Real.exp (-Φ (w + ζ))) := fun ζ ↦ by
      by_cases h0 : k (t⁻¹ • ζ) = 0
      · rw [h0, zero_mul]; positivity
      have hζ : ‖ζ‖ < t :=
        mem_ball_zero_iff.1 (hkt.tsupport_subset (subset_tsupport _ h0))
      have hqle : q (w + ζ) ≤ 2 * t ^ 2 := by
        simp only [hq, add_sub_cancel_left]
        linarith [pow_le_pow_left₀ (norm_nonneg ζ) hζ.le 2]
      have h2 : Real.exp (-φ (w + ζ)) ^ 2
          ≤ Real.exp (-Φ (w + ζ)) * (2 * t ^ 2) ^ (n + 1) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hq0 _).le hqle _) (Real.exp_nonneg _))
        rw [hΦexp]
        exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (by positivity))
      refine (mul_le_of_le_one_left (sq_nonneg _) (hk.mem_Icc _).2).trans ?_
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (by ring)
    have hi : Integrable fun ζ ↦ ‖u (w + ζ)‖ ^ 2 * Real.exp (-Φ (w + ζ)) :=
      hui.comp_add_left w
    refine (integral_mono_of_nonneg (.of_forall fun ζ ↦
      mul_nonneg (hkt.nonneg ζ) (sq_nonneg _)) (hi.const_mul _) (.of_forall h1)).trans ?_
    rw [integral_const_mul,
      integral_add_left_eq_self (fun x ↦ ‖u x‖ ^ 2 * Real.exp (-Φ x)) w]
    exact mul_le_mul_of_nonneg_left huA (by positivity)
  rw [hkint] at hsub
  have h2 : Real.exp (2 * M' * t ^ 2) ≤ Real.exp (2 * M') :=
    Real.exp_le_exp.2 (mul_le_of_le_one_right (by positivity) ht1)
  have h3 := hsub.trans (mul_le_mul h2 hrhs
    (integral_nonneg fun ζ ↦ mul_nonneg (hkt.nonneg ζ) (sq_nonneg _)) (Real.exp_nonneg _))
  have h4 : (2 * t ^ 2) ^ (n + 1) = 2 ^ (n + 1) * t ^ 2 * t ^ d := by
    rw [hdn, mul_pow, pow_mul]
    ring
  have h5 : (‖u w‖ * Real.exp (-φ w)) ^ 2 * K₀
      ≤ Real.exp (2 * M') * 2 ^ (n + 1) * A * t ^ 2 := by
    refine le_of_mul_le_mul_right ?_ (pow_pos ht0 d)
    rw [h4] at h3
    exact le_trans (le_of_eq (by ring)) (h3.trans_eq (by ring))
  rw [div_mul_eq_mul_div, le_div_iff₀ hK₀0]
  exact h5

/-- The solution of `∂̄u = ∂̄F` with the singular weight, for `∂̄F` supported in the shell
`1/2 ≤ |z - w| ≤ 1`: it is bounded in `L²(e^{-2φ})` and it is `O(t)` at `w`. -/
theorem exists_small_solution (n : ℕ) {m : ℝ} (hm : 0 < m) (M G : ℝ) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ φ : Cn n → ℝ, IsSmoothWeight m M φ → ∀ (w : Cn n)
      (F : Cn n → ℂ), ContDiff ℝ ∞ F →
      (∀ x, ‖conjWirtingerDeriv F x‖ * Real.exp (-φ x) ≤ G) →
      (∀ x, conjWirtingerDeriv F x ≠ 0 → 1 / 2 ≤ ‖x - w‖ ∧ ‖x - w‖ ≤ 1) →
      ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∃ u : Cn n → ℂ, ContDiff ℝ ∞ u ∧
        (∀ x, conjWirtingerDeriv u x = conjWirtingerDeriv F x) ∧
        (Integrable fun x ↦ ‖u x‖ ^ 2 * Real.exp (-2 * φ x)) ∧
        ∫ x, ‖u x‖ ^ 2 * Real.exp (-2 * φ x) ≤ A ∧
        (‖u w‖ * Real.exp (-φ w)) ^ 2 ≤ D * t ^ 2 := by
  obtain ⟨k, hk⟩ := exists_isCutoff n (r₁ := 1 / 2) (r₂ := 1) (by norm_num) (by norm_num)
  set K₀ : ℝ := ∫ ζ, k ζ
  have hK₀0 : 0 < K₀ := hk.integral_pos (by norm_num)
  set V : ℝ := volume.real (closedBall (0 : Cn n) 1)
  have : 0 ≤ V := measureReal_nonneg
  set c₀ : ℝ := min 1 (m / (n + 1)) ^ (n + 1)
  have hc₀0 : 0 < c₀ := pow_pos (lt_min one_pos (by positivity)) _
  set A₀ : ℝ := G ^ 2 * Real.exp m * 4 ^ (n + 1) with hA₀
  set A : ℝ := m⁻¹ * (A₀ * V)
  have : 0 ≤ A := by positivity
  set D : ℝ := Real.exp (2 * max M 0) * 2 ^ (n + 1) * A / K₀
  refine ⟨c₀⁻¹ * A, D, by positivity, by positivity,
    fun φ hφ w F hF hgG hgsupp t ht0 ht2 ↦ ?_⟩
  have hw := hφ.isWeight
  have htsq : t ^ 2 ≤ 1 := pow_le_one₀ ht0.le (by linarith)
  -- the singular weight
  set q : Cn n → ℝ := fun x ↦ ‖x - w‖ ^ 2 + t ^ 2 with hq
  have hq0 : ∀ x, 0 < q x := fun x ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos ht0 2)
  set Φ : Cn n → ℝ := singularWeight φ m w t
  obtain ⟨hΦs, hΦlevi⟩ := contDiff_and_levi_singularWeight hφ w ht0
  have hΦexp : ∀ x, Real.exp (-Φ x) * q x ^ (n + 1)
      = Real.exp (-φ x) ^ 2 * Real.exp (m * ‖x - w‖ ^ 2) :=
    exp_neg_singularWeight_mul φ m w ht0
  have hec : Continuous fun x ↦ Real.exp (-Φ x) := Real.continuous_exp.comp hΦs.continuous.neg
  have hg := isClosedForm_dbar hF
  have hgc : Continuous (conjWirtingerDeriv F) := hg.contDiff.continuous
  have hgb : ∀ x, ‖conjWirtingerDeriv F x‖ ^ 2 * Real.exp (-Φ x)
      ≤ (closedBall w 1).indicator (fun _ ↦ A₀) x := fun x ↦ by
    by_cases h0 : conjWirtingerDeriv F x = 0
    · rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul]
      exact indicator_nonneg (fun _ _ ↦ by positivity) _
    have hr := hgsupp x h0
    rw [indicator_of_mem (by rw [mem_closedBall, dist_eq_norm]; exact hr.2)]
    have hq4 : 1 / 4 ≤ q x := by
      have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hr.1 2
      have h3 := sq_nonneg t
      simp only [hq]
      linarith
    have h2 : Real.exp (-Φ x)
        ≤ Real.exp (-φ x) ^ 2 * Real.exp (m * ‖x - w‖ ^ 2) * 4 ^ (n + 1) := by
      rw [← hΦexp x, mul_assoc, ← mul_pow]
      refine le_mul_of_one_le_right (Real.exp_nonneg _) (one_le_pow₀ ?_)
      linarith
    have h3 : Real.exp (m * ‖x - w‖ ^ 2) ≤ Real.exp m := by
      refine Real.exp_le_exp.2 (mul_le_of_le_one_right hm.le (pow_le_one₀ (norm_nonneg _) hr.2))
    calc ‖conjWirtingerDeriv F x‖ ^ 2 * Real.exp (-Φ x)
        ≤ ‖conjWirtingerDeriv F x‖ ^ 2
            * (Real.exp (-φ x) ^ 2 * Real.exp (m * ‖x - w‖ ^ 2) * 4 ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = (‖conjWirtingerDeriv F x‖ * Real.exp (-φ x)) ^ 2 * Real.exp (m * ‖x - w‖ ^ 2)
            * 4 ^ (n + 1) := by ring
      _ ≤ A₀ := by
          rw [hA₀]
          gcongr
          exact hgG x
  obtain ⟨hgint, hgA⟩ := integrable_and_integral_le_of_le_indicator
    ((hgc.norm.pow 2).mul hec) (fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) hgb
  obtain ⟨u, hu, hdu, hui, huA⟩ := hormander hΦs hm hΦlevi hg hgint
  have huA' : ∫ x, ‖u x‖ ^ 2 * Real.exp (-Φ x) ≤ A :=
    huA.trans (mul_le_mul_of_nonneg_left hgA (inv_nonneg.2 hm.le))
  have hec' : Continuous fun x ↦ Real.exp (-2 * φ x) :=
    Real.continuous_exp.comp (continuous_const.mul hw.continuous)
  have he2 : ∀ x, Real.exp (-2 * φ x) = Real.exp (-φ x) ^ 2 := fun x ↦ by
    rw [← Real.exp_natCast_mul]; ring_nf
  -- `u ∈ L²(e^{-2φ})`
  have hcmp : ∀ x, ‖u x‖ ^ 2 * Real.exp (-2 * φ x)
      ≤ c₀⁻¹ * (‖u x‖ ^ 2 * Real.exp (-Φ x)) := fun x ↦ by
    have h1 : c₀ * Real.exp (-2 * φ x) ≤ Real.exp (-Φ x) := by
      refine le_of_mul_le_mul_right ?_ (pow_pos (hq0 x) (n + 1))
      rw [hΦexp, ← he2, mul_right_comm, mul_comm (Real.exp (-2 * φ x))]
      exact mul_le_mul_of_nonneg_right (exp_mul_sq_bound hm n htsq) (Real.exp_nonneg _)
    rw [le_inv_mul_iff₀ hc₀0, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have hu2 : Integrable fun x ↦ ‖u x‖ ^ 2 * Real.exp (-2 * φ x) :=
    (hui.const_mul c₀⁻¹).mono' ((hu.continuous.norm.pow 2).mul hec').aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hcmp x)
  have hu2A : ∫ x, ‖u x‖ ^ 2 * Real.exp (-2 * φ x) ≤ c₀⁻¹ * A := by
    refine (integral_mono hu2 (hui.const_mul _) hcmp).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left huA' (inv_nonneg.2 hc₀0.le)
  have huR : Differentiable ℝ u := hu.differentiable (by simp)
  -- `u` is small at `w`
  have huh : DifferentiableOn ℂ u (ball w t) := fun x hx ↦ by
    refine (DifferentiableAt.differentiableWithinAt ?_)
    refine (differentiableAt_iff_conjWirtingerDeriv_eq_zero (huR x)).2 ?_
    rw [show conjWirtingerDeriv u x = conjWirtingerDeriv F x from hdu x]
    by_contra h
    rw [mem_ball, dist_eq_norm] at hx
    linarith [(hgsupp x h).1]
  exact ⟨u, hu, hdu, hu2, hu2A,
    sq_norm_mul_exp_le_of_singularWeight hφ hm hk w ht0 htsq huh hui huA'⟩

/-- A smooth function localised at `w` that behaves like a peak function: `e^H θ(· - w)`, where
`Re H` is a gauge of the weight near `w` and `θ` a cut-off. -/
private lemma exists_peak_function {φ : Cn n → ℝ} {C₂ B : ℝ} (hB : 0 < B) {k : Cn n → ℝ}
    (hk : IsCutoff (1 / 2) 1 k) (hkB : ∀ ζ, ‖fderiv ℝ k ζ‖ ≤ B)
    (hksupp : ∀ ζ, fderiv ℝ k ζ ≠ 0 → 1 / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1) (w : Cn n) {H : Cn n → ℂ}
    (hH : Differentiable ℂ H) (hgauge : ∀ x, ‖x - w‖ ≤ 1 → |φ x - (H (x - w)).re| ≤ C₂) :
    ∃ F : Cn n → ℂ, ContDiff ℝ ∞ F ∧
      (∀ x, ‖conjWirtingerDeriv F x‖ * Real.exp (-φ x) ≤ B * Real.exp C₂) ∧
      (∀ x, conjWirtingerDeriv F x ≠ 0 → 1 / 2 ≤ ‖x - w‖ ∧ ‖x - w‖ ≤ 1) ∧
      (∀ x, ‖F x‖ ^ 2 * Real.exp (-2 * φ x) ≤
        (closedBall w 1).indicator (fun _ ↦ Real.exp C₂ ^ 2) x) ∧
      Real.exp (-C₂) ≤ ‖F w‖ * Real.exp (-φ w) := by
  have he2 : ∀ x, Real.exp (-2 * φ x) = Real.exp (-φ x) ^ 2 := fun x ↦ by
    rw [← Real.exp_natCast_mul]; ring_nf
  set h₀ : Cn n → ℂ := fun x ↦ cexp (H (x - w))
  have hh₀d : Differentiable ℂ h₀ := (hH.comp (differentiable_id.sub_const w)).cexp
  have hh₀n : ∀ x, ‖h₀ x‖ * Real.exp (-φ x) = Real.exp ((H (x - w)).re - φ x) := fun x ↦ by
    change ‖cexp (H (x - w))‖ * _ = _
    rw [Complex.norm_exp, ← Real.exp_add]
    ring_nf
  have hh₀le : ∀ x, ‖x - w‖ ≤ 1 → ‖h₀ x‖ * Real.exp (-φ x) ≤ Real.exp C₂ := fun x hx ↦ by
    rw [hh₀n, Real.exp_le_exp]
    linarith [(abs_le.1 (hgauge x hx)).1]
  set θ : Cn n → ℝ := fun x ↦ k (x - w)
  have hθs : ContDiff ℝ ∞ θ := (show ContDiff ℝ ∞ k from hk.isTest.contDiff).comp
    (contDiff_id.sub contDiff_const)
  set F : Cn n → ℂ := fun x ↦ (θ x : ℂ) * h₀ x with hFdef
  have hF : ContDiff ℝ ∞ F :=
    (ofRealCLM.contDiff.comp hθs).mul (hh₀d.contDiff_of_finiteDimensional.restrict_scalars ℝ)
  have hθ0 : ∀ x ∉ closedBall w 1, θ x = 0 := fun x hx ↦ by
    by_contra h
    refine hx ?_
    rw [mem_closedBall, dist_eq_norm]
    exact (hk.norm_lt_of_ne_zero h).le
  have hfd : ∀ x, fderiv ℝ θ x = fderiv ℝ k (x - w) := fun x ↦ fderiv_comp_sub w
  have hdbar : ∀ x, ‖conjWirtingerDeriv F x‖ ≤ ‖fderiv ℝ k (x - w)‖ * ‖h₀ x‖ := fun x ↦ by
    rw [← hfd]
    exact norm_dbar_ofReal_mul_le (hθs.differentiable (by simp) x) (hh₀d x)
  have hgsupp : ∀ x, conjWirtingerDeriv F x ≠ 0 → 1 / 2 ≤ ‖x - w‖ ∧ ‖x - w‖ ≤ 1 := fun x h ↦ by
    refine hksupp _ fun h0 ↦ h ?_
    have h1 := hdbar x
    rw [h0, norm_zero, zero_mul] at h1
    exact norm_le_zero_iff.1 h1
  have hgG : ∀ x, ‖conjWirtingerDeriv F x‖ * Real.exp (-φ x) ≤ B * Real.exp C₂ := fun x ↦ by
    by_cases h : conjWirtingerDeriv F x = 0
    · rw [h, norm_zero, zero_mul]
      positivity
    refine (mul_le_mul_of_nonneg_right ((hdbar x).trans
      (mul_le_mul_of_nonneg_right (hkB _) (norm_nonneg _))) (Real.exp_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hh₀le x (hgsupp x h).2) hB.le
  refine ⟨F, hF, hgG, hgsupp, fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ closedBall w 1
    · rw [indicator_of_mem hx, he2, ← mul_pow]
      rw [mem_closedBall, dist_eq_norm] at hx
      refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (hh₀le x hx)) 2
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      rw [hFdef, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk.mem_Icc _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hk.mem_Icc _).2
    · simp [hFdef, hθ0 x hx, hx]
  · have h1 : θ w = 1 := hk.eq_one _ (by simp)
    have h2 : F w = h₀ w := by simp [hFdef, h1]
    rw [h2, hh₀n, Real.exp_le_exp]
    have h3 := (abs_le.1 (hgauge w (by simp))).2
    linarith

/-- The lower bound of the diagonal for smooth weights. -/
theorem exists_diagonal_ge_smooth (n : ℕ) {m : ℝ} (hm : 0 < m) (M : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ φ : Cn n → ℝ, IsSmoothWeight m M φ → ∀ w,
      c ≤ (fockKernel φ w w).re * Real.exp (-2 * φ w) := by
  obtain ⟨Cg, hCg⟩ := exists_global_gauge n M
  set C₂ := Cg 2
  obtain ⟨k, hk, B, hB, hkB, hksupp⟩ := exists_cutoff_fderiv n
  set V : ℝ := volume.real (closedBall (0 : Cn n) 1)
  have : 0 ≤ V := measureReal_nonneg
  obtain ⟨A, D, hA0, hD0, hsol⟩ := exists_small_solution n hm M (B * Real.exp C₂)
  set t : ℝ := min (1 / 2) (Real.exp (-C₂) / (2 * √(D + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht2 : t ≤ 1 / 2 := min_le_left _ _
  have hDt : D * t ^ 2 ≤ (Real.exp (-C₂) / 2) ^ 2 := by
    have h1 : t ^ 2 ≤ (Real.exp (-C₂) / (2 * √(D + 1))) ^ 2 :=
      pow_le_pow_left₀ ht0.le (min_le_right _ _) 2
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)] at h1
    refine (mul_le_mul_of_nonneg_left h1 hD0).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Real.exp (-C₂))]
  set E : ℝ := 2 * (Real.exp C₂ ^ 2 * V) + 2 * A + 1 with hE
  have hE0 : 0 < E := by positivity
  refine ⟨(Real.exp (-C₂) / 2) ^ 2 / E, by positivity, fun φ hφ w ↦ ?_⟩
  have hw := hφ.isWeight
  obtain ⟨H, hH, hHb⟩ := hCg m φ hw w
  have hgauge : ∀ x, ‖x - w‖ ≤ 1 → |φ x - (H (x - w)).re| ≤ C₂ := fun x hx ↦ by
    have h1 := hHb 2 (x - w) (mem_ball_zero_iff.2 (hx.trans_lt one_lt_two))
    rwa [add_sub_cancel] at h1
  obtain ⟨F, hF, hgG, hgsupp, hFb, hFw⟩ :=
    exists_peak_function hB hk hkB hksupp w hH hgauge
  obtain ⟨u, hu, hdu, hu2, hu2A, huw2⟩ := hsol φ hφ w F hF hgG hgsupp t ht0 ht2
  have huw : ‖u w‖ * Real.exp (-φ w) ≤ Real.exp (-C₂) / 2 :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (huw2.trans hDt)
  have huR : Differentiable ℝ u := hu.differentiable (by simp)
  have hFR : Differentiable ℝ F := hF.differentiable (by simp)
  have hec' : Continuous fun x ↦ Real.exp (-2 * φ x) :=
    Real.continuous_exp.comp (continuous_const.mul hw.continuous)
  have he2 : ∀ x, Real.exp (-2 * φ x) = Real.exp (-φ x) ^ 2 := fun x ↦ by
    rw [← Real.exp_natCast_mul]; ring_nf
  -- the function `F - u`
  have hh : Differentiable ℂ (F - u) := fun x ↦ by
    refine (differentiableAt_iff_conjWirtingerDeriv_eq_zero ((hFR x).sub (huR x))).2 ?_
    rw [conjWirtingerDeriv_sub (hFR x) (huR x),
      show conjWirtingerDeriv u x = conjWirtingerDeriv F x from hdu x, sub_self]
  obtain ⟨hFi, hFA⟩ : (Integrable fun x ↦ ‖F x‖ ^ 2 * Real.exp (-2 * φ x)) ∧
      ∫ x, ‖F x‖ ^ 2 * Real.exp (-2 * φ x) ≤ Real.exp C₂ ^ 2 * V :=
    integrable_and_integral_le_of_le_indicator ((hF.continuous.norm.pow 2).mul hec')
      (fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) hFb
  obtain ⟨hhi, hhle⟩ :=
    integrable_and_integral_sq_norm_sub_le hw.continuous hF.continuous hu.continuous hFi hu2
  have hhE : ∫ x, ‖(F - u) x‖ ^ 2 * Real.exp (-2 * φ x) ≤ E := by
    refine hhle.trans ?_
    rw [hE]
    linarith
  have hlow : Real.exp (-C₂) / 2 ≤ ‖(F - u) w‖ * Real.exp (-φ w) := by
    have h1 := mul_le_mul_of_nonneg_right (norm_sub_norm_le (F w) (u w))
      (Real.exp_nonneg (-φ w))
    rw [sub_mul] at h1
    rw [Pi.sub_apply]
    linarith
  have hext := sq_norm_le_fockKernel hw ((memFock_two_iff hw.continuous).2 ⟨hh, hhi⟩) w
  have hN := re_fockKernel_self_nonneg hw w
  have h1 := pow_le_pow_left₀ (by positivity) hlow 2
  rw [mul_pow, ← he2] at h1
  rw [div_le_iff₀ hE0, mul_right_comm]
  exact h1.trans (mul_le_mul_of_nonneg_right
    (hext.trans (mul_le_mul_of_nonneg_left hhE hN)) (Real.exp_nonneg _))

end SD
