/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.Kernel
public import FockHypersurfaces.Twisted
public import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Size of the reproducing kernel for smooth weights

The estimates of `StrictDensity.Fock.KernelDecay` for a smooth weight with pointwise bounds of its
Levi form. They come from Hörmander's theorem with the weight `2φ` and from the localised estimate
for the canonical solution of `∂̄u = ∂̄F`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate ContDiff

@[expose] public noncomputable section

namespace SD

open FH TauCeti

variable {n : ℕ}

/-! ### Norms in `A²_φ` and the diagonal of the kernel -/

/-- A smooth weight with `m ω ≤ √-1 ∂∂̄φ ≤ M ω` pointwise. -/
structure IsSmoothWeight (m M : ℝ) (φ : Cn n → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  isWeight : IsWeight m M φ
  levi_mem : ∀ z v, levi φ z v ∈ Icc (m * ‖v‖ ^ 2) (M * ‖v‖ ^ 2)

/-- For an entire function, `f ∈ A²_φ` means that `|f|² e^{-2φ}` is integrable. -/
theorem memFock_two_iff {φ : Cn n → ℝ} (hφ : Continuous φ) {f : Cn n → ℂ} :
    MemFock φ 2 f ↔
      Differentiable ℂ f ∧ Integrable fun z ↦ ‖f z‖ ^ 2 * Real.exp (-2 * φ z) := by
  refine and_congr_right fun hf ↦ ?_
  have hc : Continuous fun z ↦ ‖f z‖ * Real.exp (-φ z) :=
    hf.continuous.norm.mul (Real.continuous_exp.comp hφ.neg)
  have hsq : (fun z ↦ (‖f z‖ * Real.exp (-φ z)) ^ 2)
      = fun z ↦ ‖f z‖ ^ 2 * Real.exp (-2 * φ z) := by
    funext z
    rw [mul_pow, ← Real.exp_natCast_mul]
    ring_nf
  rw [fockNorm, ite_eq_right ENNReal.ofNat_ne_top, ← hsq,
    ← memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).symm

/-- The sub-mean value inequality for `|f|² e^{-2φ}`. -/
theorem exists_submean_sq (n : ℕ) (M : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℝ) (φ : Cn n → ℝ), IsWeight m M φ → ∀ (f : Cn n → ℂ) (z : Cn n),
      DifferentiableOn ℂ f (ball z r) →
      IntegrableOn (fun x ↦ ‖f x‖ ^ 2 * Real.exp (-2 * φ x)) (ball z r) →
        (‖f z‖ * Real.exp (-φ z)) ^ 2 ≤
          C * ∫ x in ball z r, ‖f x‖ ^ 2 * Real.exp (-2 * φ x) := by
  obtain ⟨C, hC⟩ := exists_submean n M (r := r) (p := 2) hr two_pos
  refine ⟨C + 1, by positivity, fun m φ hφ f z hf hi ↦ ?_⟩
  have hsq : ∀ x, ENNReal.ofReal (‖f x‖ * Real.exp (-φ x)) ^ (2 : ℝ)
      = ENNReal.ofReal (‖f x‖ ^ 2 * Real.exp (-2 * φ x)) := fun x ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) two_pos.le, Real.rpow_two, mul_pow,
      ← Real.exp_natCast_mul]
    ring_nf
  have h := hC m φ hφ f z hf
  have h0 : (‖f z‖ * Real.exp (-φ z)) ^ 2 = ‖f z‖ ^ 2 * Real.exp (-2 * φ z) := by
    rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf
  simp only [hsq] at h
  rw [h0]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x ↦ by positivity),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg
      (integral_nonneg fun x ↦ by positivity))] at h
  refine h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ?_)
  exact integral_nonneg fun x ↦ by positivity

variable {m M : ℝ} {φ : Cn n → ℝ}

/-- `K(·, w)` belongs to `A²_φ`. -/
theorem memFock_fockKernel (hφ : IsWeight m M φ) (w : Cn n) :
    MemFock φ 2 fun z ↦ fockKernel φ z w :=
  (isReproducingKernel_fockKernel hφ).memFock w

/-- `|K(·, w)|² e^{-2φ}` is integrable. -/
theorem integrable_sq_fockKernel (hφ : IsWeight m M φ) (w : Cn n) :
    Integrable fun z ↦ ‖fockKernel φ z w‖ ^ 2 * Real.exp (-2 * φ z) :=
  ((memFock_two_iff hφ.continuous).1 (memFock_fockKernel hφ w)).2

/-- The diagonal value `K(w, w)` is the squared norm of `K(·, w)`. -/
theorem re_fockKernel_self (hφ : IsWeight m M φ) (w : Cn n) :
    (fockKernel φ w w).re = ∫ z, ‖fockKernel φ z w‖ ^ 2 * Real.exp (-2 * φ z) := by
  rw [fockKernel_self hφ, ofReal_re]

/-- The diagonal of the kernel is nonnegative. -/
theorem re_fockKernel_self_nonneg (hφ : IsWeight m M φ) (w : Cn n) :
    0 ≤ (fockKernel φ w w).re := by
  rw [re_fockKernel_self hφ]
  exact integral_nonneg fun z ↦ by positivity

/-- The diagonal of the kernel is real and nonnegative. -/
theorem norm_fockKernel_self (hφ : IsWeight m M φ) (w : Cn n) :
    ‖fockKernel φ w w‖ = (fockKernel φ w w).re := by
  conv_lhs => rw [fockKernel_self hφ]
  rw [Complex.norm_of_nonneg (integral_nonneg fun z ↦ by positivity), ← re_fockKernel_self hφ]

/-- The Cauchy–Schwarz inequality for the kernel. -/
theorem sq_norm_fockKernel_le (hφ : IsWeight m M φ) (z w : Cn n) :
    ‖fockKernel φ z w‖ ^ 2 ≤ (fockKernel φ z z).re * (fockKernel φ w w).re := by
  rw [re_fockKernel_self hφ w]
  exact sq_norm_le_fockKernel hφ (memFock_fockKernel hφ w) z

/-- The upper bound of the diagonal. -/
theorem exists_diagonal_le (n : ℕ) (m M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : Cn n → ℝ, IsWeight m M φ → ∀ w,
      (fockKernel φ w w).re * Real.exp (-2 * φ w) ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_submean_sq n M one_pos
  refine ⟨C, hC, fun φ hφ w ↦ ?_⟩
  have h1 := h m φ hφ _ w (differentiable_fockKernel hφ w).differentiableOn
    (integrable_sq_fockKernel hφ w).integrableOn
  have h2 : ∫ x in ball w 1, ‖fockKernel φ x w‖ ^ 2 * Real.exp (-2 * φ x)
      ≤ (fockKernel φ w w).re := by
    rw [re_fockKernel_self hφ w]
    exact setIntegral_le_integral (integrable_sq_fockKernel hφ w)
      (.of_forall fun x ↦ by positivity)
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hC.le)
  rw [norm_fockKernel_self hφ] at h3
  set N := (fockKernel φ w w).re
  have hN : 0 ≤ N := re_fockKernel_self_nonneg hφ w
  have he : Real.exp (-2 * φ w) = Real.exp (-φ w) ^ 2 := by
    rw [← Real.exp_natCast_mul]; ring_nf
  rw [he]
  rcases hN.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact hC.le
  refine le_of_mul_le_mul_left ?_ h0
  calc N * (N * Real.exp (-φ w) ^ 2) = (N * Real.exp (-φ w)) ^ 2 := by ring
    _ ≤ C * N := h3
    _ = N * C := mul_comm _ _

/-! ### Products and differences in `L²(e^{-2φ})` -/

/-- If `f` and `g` are square integrable for `e^{-2φ}`, then `f ḡ e^{-2φ}` is integrable. -/
theorem integrable_mul_conj_mul_exp {φ : Cn n → ℝ} (hφ : Continuous φ) {f g : Cn n → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hfi : Integrable fun z ↦ ‖f z‖ ^ 2 * Real.exp (-2 * φ z))
    (hgi : Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-2 * φ z)) :
    Integrable fun z ↦ f z * conj (g z) * (Real.exp (-2 * φ z) : ℂ) := by
  have hec : Continuous fun z ↦ Real.exp (-2 * φ z) :=
    Real.continuous_exp.comp (continuous_const.mul hφ)
  refine (hfi.add hgi).mono' (((hf.mul (continuous_conj.comp hg)).mul
    (continuous_ofReal.comp hec)).aestronglyMeasurable) (.of_forall fun z ↦ ?_)
  rw [norm_mul_ofReal_exp, norm_mul, Complex.norm_conj]
  simp only [Pi.add_apply]
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  nlinarith [sq_nonneg (‖f z‖ - ‖g z‖), norm_nonneg (f z), norm_nonneg (g z)]

/-- The squared norm of `f - g` in `L²(e^{-2φ})` is at most twice the sum of those of `f`
and `g`. -/
theorem integrable_and_integral_sq_norm_sub_le {φ : Cn n → ℝ} (hφ : Continuous φ)
    {f g : Cn n → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfi : Integrable fun z ↦ ‖f z‖ ^ 2 * Real.exp (-2 * φ z))
    (hgi : Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-2 * φ z)) :
    (Integrable fun z ↦ ‖(f - g) z‖ ^ 2 * Real.exp (-2 * φ z)) ∧
      ∫ z, ‖(f - g) z‖ ^ 2 * Real.exp (-2 * φ z) ≤
        2 * (∫ z, ‖f z‖ ^ 2 * Real.exp (-2 * φ z)) +
          2 * ∫ z, ‖g z‖ ^ 2 * Real.exp (-2 * φ z) := by
  have hsum : ∀ z, ‖(f - g) z‖ ^ 2 * Real.exp (-2 * φ z)
      ≤ 2 * (‖f z‖ ^ 2 * Real.exp (-2 * φ z)) + 2 * (‖g z‖ ^ 2 * Real.exp (-2 * φ z)) :=
    fun z ↦ by
      have h1 : ‖(f - g) z‖ ^ 2 ≤ 2 * ‖f z‖ ^ 2 + 2 * ‖g z‖ ^ 2 := by
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f z) (g z)) 2
        rw [Pi.sub_apply]
        nlinarith [sq_nonneg (‖f z‖ - ‖g z‖)]
      exact (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans_eq (by ring)
  have hsumi := (hfi.const_mul 2).add (hgi.const_mul 2)
  have hi : Integrable fun z ↦ ‖(f - g) z‖ ^ 2 * Real.exp (-2 * φ z) :=
    hsumi.mono' (((hf.sub hg).norm.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul hφ))).aestronglyMeasurable
      (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hsum z)
  refine ⟨hi, (integral_mono hi hsumi hsum).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hfi.const_mul 2) (hgi.const_mul 2), integral_const_mul, integral_const_mul]

/-! ### Cut-off functions -/

/-- `∂̄(θf) = f ∂̄θ` for a holomorphic `f`: the bound of its norm. -/
theorem norm_dbar_ofReal_mul_le {θ : Cn n → ℝ} {f : Cn n → ℂ} {z : Cn n}
    (hθ : DifferentiableAt ℝ θ z) (hf : DifferentiableAt ℂ f z) :
    ‖conjWirtingerDeriv (fun x ↦ (θ x : ℂ) * f x) z‖ ≤ ‖fderiv ℝ θ z‖ * ‖f z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h1 : HasFDerivAt (fun x ↦ (θ x : ℂ)) (ofRealCLM.comp (fderiv ℝ θ z)) z :=
    ofRealCLM.hasFDerivAt.comp z hθ.hasFDerivAt
  have hfR : DifferentiableAt ℝ f z := hf.restrictScalars ℝ
  have hI : fderiv ℝ f z (I • v) = I * fderiv ℝ f z v := by
    rw [hf.fderiv_restrictScalars ℝ]
    simp
  have key : conjWirtingerDeriv (fun x ↦ (θ x : ℂ) * f x) z v
      = (2 : ℂ)⁻¹ * ((fderiv ℝ θ z v : ℂ) + I * (fderiv ℝ θ z (I • v) : ℂ)) * f z := by
    have h2 : HasFDerivAt (fun x ↦ (θ x : ℂ) * f x)
        ((θ z : ℂ) • fderiv ℝ f z + f z • ofRealCLM.comp (fderiv ℝ θ z)) z :=
      h1.mul hfR.hasFDerivAt
    rw [conjWirtingerDeriv_apply, h2.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ofRealCLM_apply, smul_eq_mul, hI]
    linear_combination ((2 : ℂ)⁻¹ * (θ z : ℂ) * fderiv ℝ f z v) * I_mul_I
  rw [key, norm_mul, norm_mul]
  have h2 : ‖(fderiv ℝ θ z v : ℂ) + I * (fderiv ℝ θ z (I • v) : ℂ)‖
      ≤ 2 * (‖fderiv ℝ θ z‖ * ‖v‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul, Complex.norm_real, Complex.norm_real, two_mul]
    refine add_le_add ((fderiv ℝ θ z).le_opNorm v) (((fderiv ℝ θ z).le_opNorm _).trans_eq ?_)
    rw [norm_smul, norm_I, one_mul]
  calc ‖(2 : ℂ)⁻¹‖ * ‖(fderiv ℝ θ z v : ℂ) + I * (fderiv ℝ θ z (I • v) : ℂ)‖ * ‖f z‖
      ≤ 2⁻¹ * (2 * (‖fderiv ℝ θ z‖ * ‖v‖)) * ‖f z‖ := by
        rw [norm_inv, RCLike.norm_ofNat]
        gcongr
    _ = ‖fderiv ℝ θ z‖ * ‖f z‖ * ‖v‖ := by ring

/-- The cut-off used here, with the bound of its derivative. -/
theorem exists_cutoff_fderiv (n : ℕ) :
    ∃ k : Cn n → ℝ, IsCutoff (1 / 2) 1 k ∧ ∃ B : ℝ, 0 < B ∧ (∀ ζ, ‖fderiv ℝ k ζ‖ ≤ B) ∧
      ∀ ζ, fderiv ℝ k ζ ≠ 0 → 1 / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1 := by
  obtain ⟨k, hk⟩ := exists_isCutoff n (r₁ := 1 / 2) (r₂ := 1) (by norm_num) (by norm_num)
  have hks : ContDiff ℝ ∞ k := hk.isTest.contDiff
  obtain ⟨B, hB⟩ := (hks.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hk.isTest.hasCompactSupport.fderiv ℝ)
  refine ⟨k, hk, |B| + 1, by positivity,
    fun ζ ↦ (hB ζ).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)),
    fun ζ h ↦ ⟨?_, ?_⟩⟩
  · by_contra hlt
    refine h ?_
    have : k =ᶠ[𝓝 ζ] fun _ ↦ 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (not_le.1 hlt)]
        with x hx
      exact hk.eq_one x (mem_closedBall_zero_iff.2 (le_of_lt hx))
    rw [this.fderiv_eq, fderiv_const_apply]
  · by_contra hlt
    refine h (fderiv_of_notMem_tsupport ℝ fun hζ ↦ hlt ?_)
    exact (mem_ball_zero_iff.1 (hk.isTest.tsupport_subset hζ)).le

/-- `exp(-κ √(1 + ‖z - w‖²))`, the weight of the localised estimate. -/
def locWeight (κ : ℝ) (w z : Cn n) : ℝ :=
  Real.exp (-κ * √(1 + ‖z - w‖ ^ 2))

/-- The weight of the localised estimate is continuous. -/
theorem continuous_locWeight (κ : ℝ) (w : Cn n) : Continuous (locWeight κ w) :=
  Real.continuous_exp.comp (continuous_const.mul (Real.continuous_sqrt.comp
    (continuous_const.add ((continuous_id.sub continuous_const).norm.pow 2))))

/-- The weight of the localised estimate is nonnegative. -/
theorem locWeight_nonneg (κ : ℝ) (w z : Cn n) : 0 ≤ locWeight κ w z :=
  Real.exp_nonneg _

/-- The weight of the localised estimate is at most `1`. -/
theorem locWeight_le_one {κ : ℝ} (hκ : 0 ≤ κ) (w z : Cn n) : locWeight κ w z ≤ 1 :=
  Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ) (Real.sqrt_nonneg _))

/-- The weight of the localised estimate is small far from `w`. -/
theorem locWeight_le {κ : ℝ} (hκ : 0 ≤ κ) {w z : Cn n} {d : ℝ} (hd : d ≤ ‖z - w‖) :
    locWeight κ w z ≤ Real.exp (-κ * d) := by
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (hd.trans ?_) (neg_nonpos.2 hκ))
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

/-- The weight of the localised estimate is bounded below near `w`. -/
theorem le_locWeight {κ : ℝ} (hκ : 0 ≤ κ) {w z : Cn n} (h : z ∈ ball w 1) :
    Real.exp (-κ * 2) ≤ locWeight κ w z := by
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.2 hκ))
  rw [mem_ball, dist_eq_norm] at h
  refine Real.sqrt_le_iff.2 ⟨two_pos.le, ?_⟩
  nlinarith [norm_nonneg (z - w)]

/-! ### The key identity -/

/-- The canonical solution of `∂̄u = ∂̄F` for the weight `2φ`: `F - u` is the projection of `F`
onto `A²_φ`, and `|F - ∫ F conj K|` is controlled by `∂̄F` near `w`. -/
theorem exists_key_estimate (n : ℕ) {m : ℝ} (hm : 0 < m) (M : ℝ) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ φ : Cn n → ℝ, IsSmoothWeight m M φ → ∀ F : Cn n → ℂ,
      ContDiff ℝ ∞ F → HasCompactSupport F → ∀ w : Cn n,
      (∀ z ∈ ball w 1, conjWirtingerDeriv F z = 0) →
        (‖F w - ∫ z, F z * conj (fockKernel φ z w) * (Real.exp (-2 * φ z) : ℂ)‖ *
            Real.exp (-φ w)) ^ 2 ≤
          C * ∫ z, ‖conjWirtingerDeriv F z‖ ^ 2 * Real.exp (-2 * φ z) * locWeight κ w z := by
  set κ : ℝ := min (2 * m) √(m / 2)
  have hκ : 0 < κ := lt_min (by positivity) (Real.sqrt_pos.2 (by positivity))
  have hκc : κ ≤ 2 * m := min_le_left _ _
  have hκ2 : κ ^ 2 ≤ 2 * m / 4 := by
    have h := pow_le_pow_left₀ hκ.le (min_le_right (2 * m) √(m / 2)) 2
    rw [Real.sq_sqrt (by positivity)] at h
    exact h.trans_eq (by ring)
  obtain ⟨Cs, hCs, hsub⟩ := exists_submean_sq n M one_pos
  refine ⟨κ, Cs * Real.exp (κ * 2) * (16 / (3 * (2 * m))), hκ, by positivity,
    fun φ hφ F hF hFc w hF0 ↦ ?_⟩
  have h2φ : ContDiff ℝ ∞ fun z ↦ 2 * φ z := contDiff_const.mul hφ.contDiff
  have hlevi : ∀ z v, 2 * m * ‖v‖ ^ 2 ≤ levi (fun z ↦ 2 * φ z) z v := fun z v ↦ by
    rw [levi_const_mul 2 (contDiff_infty.1 hφ.contDiff 2).contDiffAt, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hφ.levi_mem z v).1 two_pos.le
  have hexp : ∀ z, Real.exp (-(2 * φ z)) = Real.exp (-2 * φ z) := fun z ↦ by rw [neg_mul]
  have hec : Continuous fun z ↦ Real.exp (-2 * φ z) :=
    Real.continuous_exp.comp (continuous_const.mul hφ.contDiff.continuous)
  have hg := isClosedForm_dbar hF
  have hgc : Continuous (conjWirtingerDeriv F) := hg.contDiff.continuous
  have hgs : HasCompactSupport (conjWirtingerDeriv F) :=
    HasCompactSupport.intro hFc fun x hx ↦ by
      ext v
      simp [conjWirtingerDeriv_apply, fderiv_of_notMem_tsupport ℝ hx]
  have hgint : Integrable fun z ↦ ‖conjWirtingerDeriv F z‖ ^ 2 * Real.exp (-(2 * φ z)) := by
    simp only [hexp]
    have hs : HasCompactSupport fun z ↦ ‖conjWirtingerDeriv F z‖ ^ 2 :=
      HasCompactSupport.intro hgs fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, zero_pow two_ne_zero]
    exact ((hgc.norm.pow 2).mul hec).integrable_of_hasCompactSupport
      (hs.mul_right (f' := fun z ↦ Real.exp (-2 * φ z)))
  obtain ⟨u, hu, hdu, hui, horth⟩ :=
    exists_canonical_solution (by positivity : (0 : ℝ) < 2 * m) h2φ hlevi hg hgint
  have hloc := localized_estimate (by positivity : (0 : ℝ) < 2 * m) hκ hκc hκ2 h2φ hlevi hg hgint
    hu hdu hui horth w
  have huR : Differentiable ℝ u := hu.differentiable (by simp)
  have hFR : Differentiable ℝ F := hF.differentiable (by simp)
  -- `F - u` is entire
  have hh : Differentiable ℂ (F - u) := fun z ↦ by
    refine (differentiableAt_iff_conjWirtingerDeriv_eq_zero ((hFR z).sub (huR z))).2 ?_
    rw [conjWirtingerDeriv_sub (hFR z) (huR z),
      show conjWirtingerDeriv u z = conjWirtingerDeriv F z from hdu z, sub_self]
  simp only [hexp] at hui horth hloc
  have hFi : Integrable fun z ↦ ‖F z‖ ^ 2 * Real.exp (-2 * φ z) := by
    have hs : HasCompactSupport fun z ↦ ‖F z‖ ^ 2 :=
      hFc.comp_left (g := fun a : ℂ ↦ ‖a‖ ^ 2) (by simp)
    exact ((hF.continuous.norm.pow 2).mul hec).integrable_of_hasCompactSupport
      (hs.mul_right (f' := fun z ↦ Real.exp (-2 * φ z)))
  have hhi := (integrable_and_integral_sq_norm_sub_le hφ.isWeight.continuous hF.continuous
    hu.continuous hFi hui).1
  have hrep := (isReproducingKernel_fockKernel hφ.isWeight).reproduces (F - u)
    ((memFock_two_iff hφ.isWeight.continuous).2 ⟨hh, hhi⟩) w
  -- the orthogonality of `u` to the kernel
  have hKc : Continuous fun z ↦ fockKernel φ z w :=
    (differentiable_fockKernel hφ.isWeight w).continuous
  have huK := horth _ (differentiable_fockKernel hφ.isWeight w)
    (integrable_sq_fockKernel hφ.isWeight w)
  have hFint : Integrable fun z ↦ F z * conj (fockKernel φ z w) * (Real.exp (-2 * φ z) : ℂ) :=
    ((hF.continuous.mul (continuous_conj.comp hKc)).mul
      (continuous_ofReal.comp hec)).integrable_of_hasCompactSupport hFc.mul_right.mul_right
  have huint := integrable_mul_conj_mul_exp hφ.isWeight.continuous hu.continuous hKc hui
    (integrable_sq_fockKernel hφ.isWeight w)
  have hid : F w - ∫ z, F z * conj (fockKernel φ z w) * (Real.exp (-2 * φ z) : ℂ) = u w := by
    have h1 : (∫ z, (F - u) z * conj (fockKernel φ z w) * (Real.exp (-2 * φ z) : ℂ))
        = ∫ z, F z * conj (fockKernel φ z w) * (Real.exp (-2 * φ z) : ℂ) := by
      simp only [Pi.sub_apply, sub_mul]
      rw [integral_sub hFint huint, huK, sub_zero]
    rw [h1, Pi.sub_apply] at hrep
    linear_combination hrep
  rw [hid]
  -- `u` is holomorphic near `w`
  have huh : DifferentiableOn ℂ u (ball w 1) := fun z hz ↦ by
    refine (DifferentiableAt.differentiableWithinAt ?_)
    refine (differentiableAt_iff_conjWirtingerDeriv_eq_zero (huR z)).2 ?_
    rw [show conjWirtingerDeriv u z = conjWirtingerDeriv F z from hdu z, hF0 z hz]
  have h1 := hsub m φ hφ.isWeight u w huh hui.integrableOn
  have hlocint : Integrable fun z ↦ ‖u z‖ ^ 2 * Real.exp (-2 * φ z) * locWeight κ w z := by
    refine hui.mono' (((hu.continuous.norm.pow 2).mul hec).mul
      (continuous_locWeight κ w)).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (locWeight_nonneg _ _ _))]
    exact mul_le_of_le_one_right (by positivity) (locWeight_le_one hκ.le _ _)
  have h2 : ∫ z in ball w 1, ‖u z‖ ^ 2 * Real.exp (-2 * φ z) ≤
      Real.exp (κ * 2) * ∫ z, ‖u z‖ ^ 2 * Real.exp (-2 * φ z) * locWeight κ w z := by
    rw [← integral_const_mul]
    refine le_trans ?_ (setIntegral_le_integral (s := ball w 1) (hlocint.const_mul _)
      (.of_forall fun z ↦ mul_nonneg (Real.exp_nonneg _)
        (mul_nonneg (by positivity) (locWeight_nonneg _ _ _))))
    refine setIntegral_mono_on hui.integrableOn (hlocint.const_mul _).integrableOn
      measurableSet_ball fun z hz ↦ ?_
    rw [mul_left_comm]
    refine le_mul_of_one_le_right (by positivity) ?_
    have h3 := mul_le_mul_of_nonneg_left (le_locWeight hκ.le hz) (Real.exp_nonneg (κ * 2))
    rwa [← Real.exp_add, show κ * 2 + -κ * 2 = 0 by ring, Real.exp_zero] at h3
  refine h1.trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h2.trans ?_) hCs.le
  exact mul_le_mul_of_nonneg_left hloc (Real.exp_nonneg _)

/-! ### Decay away from the diagonal -/

/-- A bound of the weighted diagonal bounds the weighted kernel everywhere. -/
theorem norm_fockKernel_mul_exp_le (hφ : IsWeight m M φ) {C : ℝ} (hC : 0 ≤ C)
    (hdiag : ∀ x, (fockKernel φ x x).re * Real.exp (-φ x) ^ 2 ≤ C) (z w : Cn n) :
    ‖fockKernel φ z w‖ * Real.exp (-φ z - φ w) ≤ C := by
  refine le_of_pow_le_pow_left₀ two_ne_zero hC ?_
  rw [show Real.exp (-φ z - φ w) = Real.exp (-φ z) * Real.exp (-φ w) by
    rw [← Real.exp_add, sub_eq_add_neg], sq C]
  refine le_trans ?_ (mul_le_mul (hdiag z) (hdiag w)
    (mul_nonneg (re_fockKernel_self_nonneg hφ w) (sq_nonneg _)) hC)
  have h := mul_le_mul_of_nonneg_right (sq_norm_fockKernel_le hφ z w)
    (sq_nonneg (Real.exp (-φ z) * Real.exp (-φ w)))
  exact (mul_pow _ _ 2).trans_le (h.trans_eq (by ring))

/-- The `∂̄` of a cut-off of `K(·, w)` around `z`, weighted by `locWeight`, is exponentially small
in the distance of `z` and `w`. -/
private lemma integral_dbar_cutoff_kernel_le (hφ : IsWeight m M φ) {κ B : ℝ} (hκ : 0 ≤ κ)
    {k : Cn n → ℝ} (hk : Differentiable ℝ k) (hkB : ∀ ζ, ‖fderiv ℝ k ζ‖ ≤ B)
    (hksupp : ∀ ζ, fderiv ℝ k ζ ≠ 0 → ‖ζ‖ ≤ 1) (z w : Cn n) :
    ∫ x, ‖conjWirtingerDeriv (fun x ↦ (k (x - z) : ℂ) * fockKernel φ x w) x‖ ^ 2 *
        Real.exp (-2 * φ x) * locWeight κ w x ≤
      (B ^ 2 * Real.exp (-κ * (‖z - w‖ - 1))) * (fockKernel φ w w).re := by
  have hdbar : ∀ x, ‖conjWirtingerDeriv (fun x ↦ (k (x - z) : ℂ) * fockKernel φ x w) x‖
      ≤ ‖fderiv ℝ k (x - z)‖ * ‖fockKernel φ x w‖ := fun x ↦ by
    rw [← fderiv_comp_sub (𝕜 := ℝ) (f := k) z]
    exact norm_dbar_ofReal_mul_le ((hk _).comp x (differentiableAt_id.sub_const z))
      (differentiable_fockKernel hφ w x)
  rw [re_fockKernel_self hφ w, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun x ↦
    mul_nonneg (by positivity) (locWeight_nonneg _ _ _))
    ((integrable_sq_fockKernel hφ w).const_mul _) (.of_forall fun x ↦ ?_)
  by_cases h0 : fderiv ℝ k (x - z) = 0
  · have h3 := hdbar x
    rw [h0, norm_zero, zero_mul] at h3
    have h4 := le_antisymm h3 (norm_nonneg _)
    simp only [h4]
    rw [zero_pow two_ne_zero, zero_mul, zero_mul]
    positivity
  have h3 := (hdbar x).trans (mul_le_mul_of_nonneg_right (hkB _) (norm_nonneg _))
  have h4 : ‖z - w‖ - 1 ≤ ‖x - w‖ := by
    have h5 := norm_sub_le_norm_sub_add_norm_sub z x w
    rw [norm_sub_rev z x] at h5
    linarith [hksupp _ h0]
  have h6 := mul_le_mul (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) h3 2) (Real.exp_nonneg (-2 * φ x)))
    (locWeight_le hκ h4) (locWeight_nonneg _ _ _) (by positivity)
  exact h6.trans_eq (by ring)

/-- Far from `w` the mass of `K(·, w)` in a ball around `z` is exponentially small: apply the key
estimate to a cut-off of `K(·, w)` around `z`. -/
private lemma integral_ball_sq_fockKernel_le {m M κ C₀ C₁ B : ℝ} {φ : Cn n → ℝ}
    (hφ : IsSmoothWeight m M φ) (hκ : 0 < κ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hB : 0 < B)
    {z w : Cn n} (hfar : 3 ≤ ‖z - w‖)
    (hkey : ∀ F : Cn n → ℂ, ContDiff ℝ ∞ F → HasCompactSupport F →
      (∀ z ∈ ball w 1, conjWirtingerDeriv F z = 0) →
        (‖F w - ∫ z, F z * conj (fockKernel φ z w) * (Real.exp (-2 * φ z) : ℂ)‖ *
            Real.exp (-φ w)) ^ 2 ≤
          C₀ * ∫ z, ‖conjWirtingerDeriv F z‖ ^ 2 * Real.exp (-2 * φ z) * locWeight κ w z)
    (hdiag : (fockKernel φ w w).re * Real.exp (-φ w) ^ 2 ≤ C₁) {k : Cn n → ℝ}
    (hk : IsCutoff (1 / 2) 1 k) (hkB : ∀ ζ, ‖fderiv ℝ k ζ‖ ≤ B)
    (hksupp : ∀ ζ, fderiv ℝ k ζ ≠ 0 → 1 / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1) :
    ∫ x in ball z (1 / 2), ‖fockKernel φ x w‖ ^ 2 * Real.exp (-2 * φ x) ≤
      √(C₀ * B ^ 2 * Real.exp κ * C₁) * Real.exp (-(κ / 2) * ‖z - w‖) *
        (Real.exp (-φ w) ^ 2)⁻¹ := by
  have hw := hφ.isWeight
  set A : ℝ := C₀ * B ^ 2 * Real.exp κ * C₁ with hA
  have hA0 : 0 < A := by positivity
  set K : Cn n → ℂ := fun x ↦ fockKernel φ x w with hKdef
  have hK : Differentiable ℂ K := differentiable_fockKernel hw w
  set θ : Cn n → ℝ := fun x ↦ k (x - z)
  have hθs : ContDiff ℝ ∞ θ := (show ContDiff ℝ ∞ k from hk.isTest.contDiff).comp
    (contDiff_id.sub contDiff_const)
  set F : Cn n → ℂ := fun x ↦ (θ x : ℂ) * K x with hFdef
  have hF : ContDiff ℝ ∞ F :=
    (ofRealCLM.contDiff.comp hθs).mul (hK.contDiff_of_finiteDimensional.restrict_scalars ℝ)
  have hθ0 : ∀ x ∉ closedBall z 1, θ x = 0 := fun x hx ↦ by
    by_contra h
    refine hx ?_
    rw [mem_closedBall, dist_eq_norm]
    exact (hk.norm_lt_of_ne_zero h).le
  have hFc : HasCompactSupport F :=
    HasCompactSupport.intro (isCompact_closedBall z 1) fun x hx ↦ by simp [hFdef, hθ0 x hx]
  have hfd : ∀ x, fderiv ℝ θ x = fderiv ℝ k (x - z) := fun x ↦ fderiv_comp_sub z
  have hdbar : ∀ x, ‖conjWirtingerDeriv F x‖ ≤ ‖fderiv ℝ k (x - z)‖ * ‖K x‖ := fun x ↦ by
    rw [← hfd]
    exact norm_dbar_ofReal_mul_le (hθs.differentiable (by simp) x) (hK x)
  have hfar1 : ∀ x ∈ ball w 1, 1 < ‖x - z‖ := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx
    have h1 := norm_sub_le_norm_sub_add_norm_sub z x w
    rw [norm_sub_rev z x] at h1
    linarith
  have hF0 : ∀ x ∈ ball w 1, conjWirtingerDeriv F x = 0 := fun x hx ↦ by
    have h0 : fderiv ℝ k (x - z) = 0 := by
      by_contra h
      exact absurd (hksupp _ h).2 (not_le.2 (hfar1 x hx))
    have h1 := hdbar x
    rw [h0, norm_zero, zero_mul] at h1
    exact norm_le_zero_iff.1 h1
  have hFw : F w = 0 := by
    have : θ w = 0 := hθ0 w fun h ↦ by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at h
      linarith
    simp [hFdef, this]
  set I₀ : ℝ := ∫ x, θ x * (‖K x‖ ^ 2 * Real.exp (-2 * φ x)) with hI₀
  have hKi : Integrable fun x ↦ ‖K x‖ ^ 2 * Real.exp (-2 * φ x) := integrable_sq_fockKernel hw w
  have hθI : ∀ x, θ x ∈ Icc (0 : ℝ) 1 := fun x ↦ hk.mem_Icc _
  have hθi : Integrable fun x ↦ θ x * (‖K x‖ ^ 2 * Real.exp (-2 * φ x)) :=
    hKi.bdd_mul hθs.continuous.aestronglyMeasurable (c := 1) (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hθI x).1]; exact (hθI x).2)
  have hI00 : 0 ≤ I₀ := integral_nonneg fun x ↦ mul_nonneg (hθI x).1 (by positivity)
  have hint : (∫ x, F x * conj (fockKernel φ x w) * (Real.exp (-2 * φ x) : ℂ)) = (I₀ : ℂ) := by
    rw [hI₀, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hFdef, hKdef]
    rw [mul_assoc (θ x : ℂ), mul_conj']
    push_cast
    ring
  have h1 := hkey F hF hFc hF0
  rw [hFw, hint, zero_sub, norm_neg, Complex.norm_of_nonneg hI00] at h1
  have h2 : ∫ x, ‖conjWirtingerDeriv F x‖ ^ 2 * Real.exp (-2 * φ x) * locWeight κ w x ≤
      (B ^ 2 * Real.exp (-κ * (‖z - w‖ - 1))) * (fockKernel φ w w).re :=
    integral_dbar_cutoff_kernel_le hw hκ.le (hk.isTest.contDiff.differentiable (by simp)) hkB
      (fun ζ h ↦ (hksupp ζ h).2) z w
  have h3 : I₀ ^ 2 ≤ A * Real.exp (-κ * ‖z - w‖) * (Real.exp (-φ w) ^ 2)⁻¹ ^ 2 := by
    have he : 0 < Real.exp (-φ w) ^ 2 := by positivity
    have h4 : (fockKernel φ w w).re ≤ C₁ * (Real.exp (-φ w) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ he]
      exact hdiag
    have h5 := h1.trans (mul_le_mul_of_nonneg_left (h2.trans
      (mul_le_mul_of_nonneg_left h4 (by positivity))) hC₀.le)
    have h6 : Real.exp (-κ * (‖z - w‖ - 1)) = Real.exp κ * Real.exp (-κ * ‖z - w‖) := by
      rw [← Real.exp_add]; ring_nf
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos he 2)]
    rw [h6, mul_pow] at h5
    have h7 := mul_le_mul_of_nonneg_right h5 he.le
    refine le_trans (le_of_eq (by ring)) (h7.trans_eq ?_)
    rw [hA]
    field_simp
  have h4 : I₀ ≤ √A * Real.exp (-(κ / 2) * ‖z - w‖) * (Real.exp (-φ w) ^ 2)⁻¹ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h3.trans_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt hA0.le,
      ← Real.exp_natCast_mul 2 (-(κ / 2) * ‖z - w‖)]
    ring_nf
  refine le_trans ?_ h4
  have h5 : ∫ x in ball z (1 / 2), ‖K x‖ ^ 2 * Real.exp (-2 * φ x) ≤ I₀ := by
    have h6 : ∫ x in ball z (1 / 2), ‖K x‖ ^ 2 * Real.exp (-2 * φ x)
        = ∫ x in ball z (1 / 2), θ x * (‖K x‖ ^ 2 * Real.exp (-2 * φ x)) := by
      refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      have : θ x = 1 := hk.eq_one _ (by
        rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact (mem_ball.1 hx).le)
      simp only [this, one_mul]
    rw [h6]
    exact setIntegral_le_integral hθi (.of_forall fun x ↦ mul_nonneg (hθI x).1 (by positivity))
  exact h5

/-- The off-diagonal decay for smooth weights. -/
theorem exists_decay_smooth (n : ℕ) {m : ℝ} (hm : 0 < m) (M : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ φ : Cn n → ℝ, IsSmoothWeight m M φ → ∀ z w,
      ‖fockKernel φ z w‖ * Real.exp (-φ z - φ w) ≤ C * Real.exp (-c * ‖z - w‖) := by
  obtain ⟨κ, C₀, hκ, hC₀, hkey⟩ := exists_key_estimate n hm M
  obtain ⟨C₁, hC₁, hdiag⟩ := exists_diagonal_le n m M
  obtain ⟨C₂, hC₂, hsub⟩ := exists_submean_sq n M (r := 1 / 2) (by norm_num)
  obtain ⟨k, hk, B, hB, hkB, hksupp⟩ := exists_cutoff_fderiv n
  set A : ℝ := C₀ * B ^ 2 * Real.exp κ * C₁
  have : 0 < A := by positivity
  set D : ℝ := √(C₂ * √A) with hD
  refine ⟨κ / 4, max D (C₁ * Real.exp (κ / 4 * 3)), by positivity,
    lt_max_of_lt_right (by positivity), fun φ hφ z w ↦ ?_⟩
  have hw := hφ.isWeight
  have hsplit : Real.exp (-φ z - φ w) = Real.exp (-φ z) * Real.exp (-φ w) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  have hdiag' : ∀ x, (fockKernel φ x x).re * Real.exp (-φ x) ^ 2 ≤ C₁ := fun x ↦ by
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_neg, ← neg_mul]
    exact hdiag φ hw x
  rcases lt_or_ge ‖z - w‖ 3 with hnear | hfar
  · refine (norm_fockKernel_mul_exp_le hw hC₁.le hdiag' z w).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
    rw [mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right hC₁.le (Real.one_le_exp ?_)
    nlinarith
  set K : Cn n → ℂ := fun x ↦ fockKernel φ x w with hKdef
  have hK : Differentiable ℂ K := differentiable_fockKernel hw w
  have hKi : Integrable fun x ↦ ‖K x‖ ^ 2 * Real.exp (-2 * φ x) := integrable_sq_fockKernel hw w
  have h5 : ∫ x in ball z (1 / 2), ‖K x‖ ^ 2 * Real.exp (-2 * φ x) ≤
      √A * Real.exp (-(κ / 2) * ‖z - w‖) * (Real.exp (-φ w) ^ 2)⁻¹ :=
    integral_ball_sq_fockKernel_le hφ hκ hC₀ hC₁ hB hfar (hkey φ hφ · · · w) (hdiag' w) hk hkB
      hksupp
  have h6 := (hsub m φ hw K z hK.differentiableOn hKi.integrableOn).trans
    (mul_le_mul_of_nonneg_left h5 hC₂.le)
  have h7 : (‖fockKernel φ z w‖ * Real.exp (-φ z - φ w)) ^ 2
      ≤ (D * Real.exp (-(κ / 4) * ‖z - w‖)) ^ 2 := by
    have he : 0 < Real.exp (-φ w) ^ 2 := by positivity
    have h8 := mul_le_mul_of_nonneg_right h6 he.le
    have h9 : (D * Real.exp (-(κ / 4) * ‖z - w‖)) ^ 2
        = C₂ * √A * Real.exp (-(κ / 2) * ‖z - w‖) := by
      rw [mul_pow, hD, Real.sq_sqrt (by positivity),
        ← Real.exp_natCast_mul 2 (-(κ / 4) * ‖z - w‖)]
      ring_nf
    rw [h9, hsplit]
    refine le_trans (le_of_eq (by simp only [hKdef]; ring)) (h8.trans_eq ?_)
    field_simp
  refine (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h7).trans ?_
  rw [neg_mul]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)

/-! ### The approximate reproducing formula -/

/-- `smoothTransition` is Lipschitz. -/
theorem exists_lipschitzWith_smoothTransition :
    ∃ B : ℝ≥0, LipschitzWith B Real.smoothTransition := by
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : Continuous (deriv Real.smoothTransition) := hs.continuous_deriv le_rfl
  have hsupp : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun x hx ↦ ?_
    rcases not_and_or.1 hx with h | h
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds (not_le.1 h)] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 1 := by
        filter_upwards [Ioi_mem_nhds (not_le.1 h)] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
  obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support hsupp
  refine ⟨B.toNNReal, lipschitzWith_of_nnNorm_deriv_le (hs.differentiable one_ne_zero) fun x ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hB x).trans (Real.le_coe_toNNReal B)

private theorem abs_sqrt_one_add_sq_sub_le (a b : ℝ) :
    |√(1 + a ^ 2) - √(1 + b ^ 2)| ≤ |a - b| := by
  have h : ∀ x : ℝ, √(1 + x ^ 2) = ‖((1 : ℝ) : ℂ) + (x : ℂ) * I‖ := fun x ↦ by
    rw [norm_add_mul_I, one_pow]
  rw [h, h]
  refine (abs_norm_sub_norm_le _ _).trans_eq ?_
  rw [add_sub_add_left_eq_sub, ← sub_mul, norm_mul, norm_I, mul_one, ← ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]

/-- The cut-off of a large ball, with a bound of its derivative that does not depend on the
radius. -/
theorem exists_large_cutoff (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (w : Cn n) (R : ℝ), ∃ χ : Cn n → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧ (∀ z, ‖z - w‖ ≤ R - 2 → χ z = 1) ∧
      (∀ z, χ z ≠ 0 → ‖z - w‖ < R) ∧ (∀ z, ‖fderiv ℝ χ z‖ ≤ B) ∧
      ∀ z, fderiv ℝ χ z ≠ 0 → R - 2 ≤ ‖z - w‖ ∧ ‖z - w‖ < R := by
  obtain ⟨B, hB⟩ := exists_lipschitzWith_smoothTransition
  refine ⟨B + 1, by positivity, fun w R ↦ ?_⟩
  set q : Cn n → ℝ := fun z ↦ √(1 + ‖z - w‖ ^ 2)
  set χ : Cn n → ℝ := fun z ↦ Real.smoothTransition (R - q z)
  have hq1 : ∀ z, ‖z - w‖ ≤ q z := fun z ↦
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have hq2 : ∀ z, q z ≤ 1 + ‖z - w‖ := fun z ↦
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg (z - w)]⟩
  have hlt : ∀ z, q z < R → ‖z - w‖ < R := fun z h ↦ (hq1 z).trans_lt h
  have hsq : ContDiff ℝ ∞ q :=
    (contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)).sqrt fun z ↦
      (by positivity : (0 : ℝ) < 1 + ‖z - w‖ ^ 2).ne'
  have hqc : Continuous q := hsq.continuous
  have hlip : LipschitzWith (B * 1) χ := by
    refine hB.comp (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm]
    refine (abs_sqrt_one_add_sq_sub_le _ _).trans ((abs_norm_sub_norm_le _ _).trans_eq ?_)
    rw [sub_sub_sub_cancel_right, dist_eq_norm]
  refine ⟨χ, Real.smoothTransition.contDiff.comp (contDiff_const.sub hsq),
    fun z ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun z hz ↦ ?_,
    fun z hz ↦ ?_, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · exact Real.smoothTransition.one_of_one_le (by linarith [hq2 z])
  · refine hlt z (not_le.1 fun h ↦ hz ?_)
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · have h := norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := z)
    rw [mul_one] at h
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  · have h1 : R - 1 ≤ q z := by
      by_contra h
      refine hz ?_
      have : χ =ᶠ[𝓝 z] fun _ ↦ 1 := by
        filter_upwards [(isOpen_lt hqc continuous_const).mem_nhds (not_le.1 h)] with x hx
        change q x < R - 1 at hx
        exact Real.smoothTransition.one_of_one_le (by linarith)
      rw [this.fderiv_eq, fderiv_const_apply]
    have h2 : q z ≤ R := by
      by_contra h
      refine hz ?_
      have : χ =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt continuous_const hqc).mem_nhds (not_le.1 h)] with x hx
        change R < q x at hx
        exact Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [this.fderiv_eq, fderiv_const_apply]
    refine ⟨by linarith [hq2 z], lt_of_le_of_ne ((hq1 z).trans h2) fun h ↦ ?_⟩
    have h3 : R < q z := by
      have h4 : ‖z - w‖ < q z := by
        refine Real.lt_sqrt_of_sq_lt (lt_one_add _)
      rwa [h] at h4
    exact absurd h3 (not_lt.2 h2)

/-- A power is dominated by an exponential. -/
theorem exists_pow_mul_exp_le (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 ≤ R → R ^ N * Real.exp (-a * R) ≤ C := by
  refine ⟨N.factorial / a ^ N, by positivity, fun R hR ↦ ?_⟩
  have h := Real.pow_div_factorial_le_exp (a * R) (by positivity) N
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div,
    le_div_iff₀ (by positivity), mul_comm, mul_comm (N.factorial : ℝ)]
  exact h

/-- A bound of an integral over a ball, with a weight `e > 0` outside the integral. -/
theorem norm_setIntegral_ball_mul_le {H : Cn n → ℂ} {w : Cn n} {R b e : ℝ} (hR : 0 < R)
    (he : 0 < e) (h : ∀ x ∈ ball w R, ‖H x‖ * e ≤ b) :
    ‖∫ x in ball w R, H x‖ * e ≤
      b * (R ^ Module.finrank ℝ (Cn n) * volume.real (ball (0 : Cn n) 1)) := by
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := ball w R) (f := H)
    (C := b * e⁻¹) measure_ball_lt_top fun x hx ↦ by
      rw [← div_eq_mul_inv, le_div_iff₀ he]
      exact h x hx
  rw [Measure.addHaar_real_ball_of_pos volume w hR] at h1
  refine (mul_le_mul_of_nonneg_right h1 he.le).trans_eq ?_
  field_simp

/-- The `∂̄` of a cut-off of `f` at radius `R`, weighted by `locWeight`, is exponentially small
in `R`. -/
private lemma integral_dbar_cutoff_le {κ B R S : ℝ} (hκ : 0 ≤ κ) (hB : 0 ≤ B) (hR : 0 < R)
    {f : Cn n → ℂ} (hf : Differentiable ℂ f) {χ : Cn n → ℝ} (hχ : Differentiable ℝ χ) {w : Cn n}
    (hS : ∀ z ∈ ball w R, ‖f z‖ * Real.exp (-φ z) ≤ S) (hχB : ∀ z, ‖fderiv ℝ χ z‖ ≤ B)
    (hχd : ∀ z, fderiv ℝ χ z ≠ 0 → R - 2 ≤ ‖z - w‖ ∧ ‖z - w‖ < R) :
    ∫ x, ‖conjWirtingerDeriv (fun x ↦ (χ x : ℂ) * f x) x‖ ^ 2 * Real.exp (-2 * φ x) *
        locWeight κ w x ≤
      (B * S) ^ 2 * Real.exp (-κ * (R - 2)) *
        (R ^ Module.finrank ℝ (Cn n) * volume.real (ball (0 : Cn n) 1)) := by
  set F : Cn n → ℂ := fun x ↦ (χ x : ℂ) * f x
  have hdbar : ∀ x, ‖conjWirtingerDeriv F x‖ ≤ ‖fderiv ℝ χ x‖ * ‖f x‖ := fun x ↦
    norm_dbar_ofReal_mul_le (hχ x) (hf x)
  have hzero : ∀ x ∉ ball w R,
      ‖conjWirtingerDeriv F x‖ ^ 2 * Real.exp (-2 * φ x) * locWeight κ w x = 0 := fun x hx ↦ by
    have h0 : fderiv ℝ χ x = 0 := by
      by_contra h
      exact hx (by rw [mem_ball, dist_eq_norm]; exact (hχd x h).2)
    have h3 := hdbar x
    rw [h0, norm_zero, zero_mul] at h3
    rw [le_antisymm h3 (norm_nonneg _), zero_pow two_ne_zero, zero_mul, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  refine (Real.le_norm_self _).trans ?_
  refine (norm_setIntegral_le_of_norm_le_const (μ := volume) (s := ball w R)
    (C := (B * S) ^ 2 * Real.exp (-κ * (R - 2))) measure_ball_lt_top fun x hx ↦ ?_).trans_eq
    (by rw [Measure.addHaar_real_ball_of_pos volume w hR])
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (locWeight_nonneg _ _ _))]
  by_cases h0 : fderiv ℝ χ x = 0
  · have h3 := hdbar x
    rw [h0, norm_zero, zero_mul] at h3
    rw [le_antisymm h3 (norm_nonneg _), zero_pow two_ne_zero, zero_mul, zero_mul]
    positivity
  have h3 : ‖conjWirtingerDeriv F x‖ * Real.exp (-φ x) ≤ B * S := by
    refine (mul_le_mul_of_nonneg_right ((hdbar x).trans
      (mul_le_mul_of_nonneg_right (hχB x) (norm_nonneg _))) (Real.exp_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hS x hx) hB
  have h4 : Real.exp (-2 * φ x) = Real.exp (-φ x) ^ 2 := by
    rw [← Real.exp_natCast_mul]; ring_nf
  rw [h4, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h3 2) (locWeight_le hκ (hχd x h0).1)
    (locWeight_nonneg _ _ _) (by positivity)

/-- The error made in replacing a cut-off at radius `R` by the ball of radius `R`, for a function
that decays exponentially. -/
private lemma norm_setIntegral_cutoff_sub_one_le {G : Cn n → ℂ} {χ : Cn n → ℝ} {w : Cn n}
    {R S C c e : ℝ} (hR : 0 < R) (he : 0 < e) (hS : 0 ≤ S) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hG : ∀ x ∈ ball w R, ‖G x‖ * e ≤ S * (C * Real.exp (-c * ‖x - w‖)))
    (hχI : ∀ z, χ z ∈ Icc (0 : ℝ) 1) (hχ1 : ∀ z, ‖z - w‖ ≤ R - 2 → χ z = 1) :
    ‖∫ x in ball w R, ((χ x : ℂ) - 1) * G x‖ * e ≤
      S * (C * Real.exp (-c * (R - 2))) *
        (R ^ Module.finrank ℝ (Cn n) * volume.real (ball (0 : Cn n) 1)) := by
  refine norm_setIntegral_ball_mul_le hR he fun x hx ↦ ?_
  by_cases hfar : ‖x - w‖ ≤ R - 2
  · rw [hχ1 x hfar, ofReal_one, sub_self, zero_mul, norm_zero, zero_mul]
    positivity
  have h5 : ‖(χ x : ℂ) - 1‖ ≤ 1 := by
    rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hχI x).1, (hχI x).2]
  rw [norm_mul, mul_assoc]
  refine (mul_le_of_le_one_left (by positivity) h5).trans ((hG x hx).trans ?_)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC) hS
  exact mul_le_mul_of_nonpos_left (not_le.1 hfar).le (neg_nonpos.2 hc)

/-- For a radius at most `4` both terms of the reproducing formula on a ball are bounded. -/
private lemma norm_sub_setIntegral_le_of_le_four {G : Cn n → ℂ} {a : ℂ} {w : Cn n}
    {R S C c d e : ℝ} (hR : 0 < R) (hR4 : R ≤ 4) (he : 0 < e) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (ha : ‖a‖ * e ≤ S)
    (hG : ∀ x ∈ ball w R, ‖G x‖ * e ≤ S * (C * Real.exp (-d * ‖x - w‖))) :
    ‖a - ∫ z in ball w R, G z‖ * e ≤
      (1 + C * (4 ^ Module.finrank ℝ (Cn n) * volume.real (ball (0 : Cn n) 1))) *
        Real.exp (c * 4) * S * Real.exp (-c * R) := by
  set N := Module.finrank ℝ (Cn n)
  set V := volume.real (ball (0 : Cn n) 1)
  have hV0 : 0 ≤ V := measureReal_nonneg
  have h1 : ‖∫ z in ball w R, G z‖ * e ≤ S * C * (R ^ N * V) := by
    refine norm_setIntegral_ball_mul_le hR he fun x hx ↦ (hG x hx).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hC ?_) hS
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hd) (norm_nonneg _))
  have h2 : S * C * (R ^ N * V) ≤ S * C * (4 ^ N * V) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hR4 N) hV0) (by positivity)
  have h3 : 1 ≤ Real.exp (c * 4) * Real.exp (-c * R) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by nlinarith)
  calc ‖a - ∫ z in ball w R, G z‖ * e
      ≤ ‖a‖ * e + ‖∫ z in ball w R, G z‖ * e := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) he.le
    _ ≤ S * (1 + C * (4 ^ N * V)) := by
        refine (add_le_add ha (h1.trans h2)).trans_eq (by ring)
    _ ≤ S * (1 + C * (4 ^ N * V)) * (Real.exp (c * 4) * Real.exp (-c * R)) :=
        le_mul_of_one_le_right (by positivity) h3
    _ = _ := by ring

/-- The key estimate applied to a cut-off of `f` at radius `R`. -/
private lemma norm_sub_setIntegral_cutoff_le {κ c C₀ B P₁ R S : ℝ} (hκ : 0 < κ) (hC₀ : 0 < C₀)
    (hB : 0 < B) (hP₁ : 0 < P₁) (hcκ : c ≤ κ / 4) (hR : 4 ≤ R) (hS0 : 0 ≤ S)
    (hpow : R ^ Module.finrank ℝ (Cn n) * Real.exp (-(κ / 2) * R) ≤ P₁) {w : Cn n}
    (hkey : ∀ F : Cn n → ℂ, ContDiff ℝ ∞ F → HasCompactSupport F →
      (∀ z ∈ ball w 1, conjWirtingerDeriv F z = 0) →
        (‖F w - ∫ z, F z * conj (fockKernel φ z w) * (Real.exp (-2 * φ z) : ℂ)‖ *
            Real.exp (-φ w)) ^ 2 ≤
          C₀ * ∫ z, ‖conjWirtingerDeriv F z‖ ^ 2 * Real.exp (-2 * φ z) * locWeight κ w z)
    {f : Cn n → ℂ} (hf : Differentiable ℂ f)
    (hS : ∀ z ∈ ball w R, ‖f z‖ * Real.exp (-φ z) ≤ S) {χ : Cn n → ℝ} (hχs : ContDiff ℝ ∞ χ)
    (hχ1 : ∀ z, ‖z - w‖ ≤ R - 2 → χ z = 1) (hχsupp : ∀ z, χ z ≠ 0 → ‖z - w‖ < R)
    (hχB : ∀ z, ‖fderiv ℝ χ z‖ ≤ B)
    (hχd : ∀ z, fderiv ℝ χ z ≠ 0 → R - 2 ≤ ‖z - w‖ ∧ ‖z - w‖ < R) :
    ‖f w - ∫ x in ball w R,
          (χ x : ℂ) * (f x * conj (fockKernel φ x w) * (Real.exp (-2 * φ x) : ℂ))‖ *
        Real.exp (-φ w) ≤
      √(C₀ * B ^ 2 * volume.real (ball (0 : Cn n) 1) * P₁ * Real.exp (κ * 2)) * S *
        Real.exp (-c * R) := by
  set d := Module.finrank ℝ (Cn n)
  set V : ℝ := volume.real (ball (0 : Cn n) 1)
  have : 0 ≤ V := measureReal_nonneg
  set G : Cn n → ℂ := fun x ↦ f x * conj (fockKernel φ x w) * (Real.exp (-2 * φ x) : ℂ) with hG
  set F : Cn n → ℂ := fun x ↦ (χ x : ℂ) * f x with hFdef
  have hF : ContDiff ℝ ∞ F :=
    (ofRealCLM.contDiff.comp hχs).mul (hf.contDiff_of_finiteDimensional.restrict_scalars ℝ)
  have hχ0 : ∀ x ∉ ball w R, χ x = 0 := fun x hx ↦ by
    by_contra h
    exact hx (by rw [mem_ball, dist_eq_norm]; exact hχsupp x h)
  have hFc : HasCompactSupport F :=
    HasCompactSupport.intro (isCompact_closedBall w R) fun x hx ↦ by
      simp [hFdef, hχ0 x fun h ↦ hx (ball_subset_closedBall h)]
  have hdbar : ∀ x, ‖conjWirtingerDeriv F x‖ ≤ ‖fderiv ℝ χ x‖ * ‖f x‖ := fun x ↦
    norm_dbar_ofReal_mul_le (hχs.differentiable (by simp) x) (hf x)
  have hF0 : ∀ x ∈ ball w 1, conjWirtingerDeriv F x = 0 := fun x hx ↦ by
    have h0 : fderiv ℝ χ x = 0 := by
      by_contra h
      rw [mem_ball, dist_eq_norm] at hx
      linarith [(hχd x h).1]
    have h1 := hdbar x
    rw [h0, norm_zero, zero_mul] at h1
    exact norm_le_zero_iff.1 h1
  have hFw : F w = f w := by
    have : χ w = 1 := hχ1 w (by rw [sub_self, norm_zero]; linarith)
    simp [hFdef, this]
  have hFint : (∫ x, F x * conj (fockKernel φ x w) * (Real.exp (-2 * φ x) : ℂ))
      = ∫ x in ball w R, (χ x : ℂ) * G x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hχ0 x hx]]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hFdef, hG]
    ring
  -- the error of the cut-off formula
  have h1 := hkey F hF hFc hF0
  rw [hFw, hFint] at h1
  have h2 : ∫ x, ‖conjWirtingerDeriv F x‖ ^ 2 * Real.exp (-2 * φ x) * locWeight κ w x ≤
      (B * S) ^ 2 * Real.exp (-κ * (R - 2)) * (R ^ d * V) :=
    integral_dbar_cutoff_le hκ.le hB.le (by linarith : (0 : ℝ) < R) hf
      (hχs.differentiable (by simp)) hS hχB hχd
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h1.trans ?_)
  have h5 : Real.exp (-κ * (R - 2))
      = Real.exp (κ * 2) * Real.exp (-(κ / 2) * R) * Real.exp (-(κ / 4) * R) ^ 2 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have h6 : Real.exp (-(κ / 4) * R) ≤ Real.exp (-c * R) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg ?_) (by linarith))
    exact hcκ
  calc C₀ * ∫ x, ‖conjWirtingerDeriv F x‖ ^ 2 * Real.exp (-2 * φ x) * locWeight κ w x
      ≤ C₀ * ((B * S) ^ 2 * Real.exp (-κ * (R - 2)) * (R ^ d * V)) :=
        mul_le_mul_of_nonneg_left h2 hC₀.le
    _ = C₀ * B ^ 2 * V * (R ^ d * Real.exp (-(κ / 2) * R)) * Real.exp (κ * 2) * S ^ 2 *
          Real.exp (-(κ / 4) * R) ^ 2 := by rw [h5]; ring
    _ ≤ C₀ * B ^ 2 * V * P₁ * Real.exp (κ * 2) * S ^ 2 * Real.exp (-c * R) ^ 2 := by
        gcongr
    _ = (√(C₀ * B ^ 2 * V * P₁ * Real.exp (κ * 2)) * S * Real.exp (-c * R)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]

/-- The approximate reproducing formula for smooth weights. -/
theorem exists_approx_smooth (n : ℕ) {m : ℝ} (hm : 0 < m) (M : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ φ : Cn n → ℝ, IsSmoothWeight m M φ → ∀ f : Cn n → ℂ,
      Differentiable ℂ f → ∀ (w : Cn n) (R S : ℝ), 2 ≤ R →
      (∀ z ∈ ball w R, ‖f z‖ * Real.exp (-φ z) ≤ S) →
        ‖f w - ∫ z in ball w R, f z * conj (fockKernel φ z w) * (Real.exp (-2 * φ z) : ℂ)‖ *
          Real.exp (-φ w) ≤ C * S * Real.exp (-c * R) := by
  obtain ⟨κ, C₀, hκ, hC₀, hkey⟩ := exists_key_estimate n hm M
  obtain ⟨c₁, C₁, hc₁, hC₁, hdec⟩ := exists_decay_smooth n hm M
  obtain ⟨B, hB, hcut⟩ := exists_large_cutoff n
  set d := Module.finrank ℝ (Cn n)
  set V : ℝ := volume.real (ball (0 : Cn n) 1)
  have : 0 ≤ V := measureReal_nonneg
  obtain ⟨P₁, hP₁, hpow₁⟩ := exists_pow_mul_exp_le d (half_pos hκ)
  obtain ⟨P₂, hP₂, hpow₂⟩ := exists_pow_mul_exp_le d (half_pos hc₁)
  set c : ℝ := min (κ / 4) (c₁ / 2)
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  set E₁ : ℝ := √(C₀ * B ^ 2 * V * P₁ * Real.exp (κ * 2))
  set E₂ : ℝ := C₁ * V * P₂ * Real.exp (c₁ * 2) with hE₂
  set E₃ : ℝ := (1 + C₁ * (4 ^ d * V)) * Real.exp (c * 4)
  have hE₁0 : 0 ≤ E₁ := Real.sqrt_nonneg _
  have hE₂0 : 0 ≤ E₂ := by positivity
  have hE₃0 : 0 < E₃ := by positivity
  refine ⟨c, E₁ + E₂ + E₃, hc0, by positivity, fun φ hφ f hf w R S hR hS ↦ ?_⟩
  have hw := hφ.isWeight
  have hwball : w ∈ ball w R := mem_ball_self (by linarith)
  have hS0 : 0 ≤ S := le_trans (by positivity) (hS w hwball)
  set K : Cn n → ℂ := fun x ↦ fockKernel φ x w with hKdef
  have hK : Differentiable ℂ K := differentiable_fockKernel hw w
  set G : Cn n → ℂ := fun x ↦ f x * conj (K x) * (Real.exp (-2 * φ x) : ℂ) with hG
  have hGc : Continuous G := (hf.continuous.mul (continuous_conj.comp hK.continuous)).mul
    (continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hw.continuous)))
  have hGi : IntegrableOn G (ball w R) :=
    (hGc.continuousOn.integrableOn_compact (isCompact_closedBall w R)).mono_set
      ball_subset_closedBall
  change ‖f w - ∫ z in ball w R, G z‖ * Real.exp (-φ w) ≤ _
  -- the size of the integrand
  have hGb : ∀ x ∈ ball w R, ‖G x‖ * Real.exp (-φ w) ≤
      S * (C₁ * Real.exp (-c₁ * ‖x - w‖)) := fun x hx ↦ by
    have h1 : ‖G x‖ * Real.exp (-φ w) =
        (‖f x‖ * Real.exp (-φ x)) * (‖fockKernel φ x w‖ * Real.exp (-φ x - φ w)) := by
      have h2 : Real.exp (-2 * φ x) = Real.exp (-φ x) * Real.exp (-φ x) := by
        rw [← Real.exp_add]; ring_nf
      have h3 : Real.exp (-φ x - φ w) = Real.exp (-φ x) * Real.exp (-φ w) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      rw [hG]
      simp only [hKdef]
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (Real.exp_nonneg _), h2, h3]
      ring
    rw [h1]
    exact mul_le_mul (hS x hx) (hdec φ hφ x w) (by positivity) hS0
  rcases lt_or_ge R 4 with hsmall | hlarge
  · refine (norm_sub_setIntegral_le_of_le_four (c := c) (by linarith : (0 : ℝ) < R) hsmall.le
      (Real.exp_pos _) hS0 hC₁.le hc₁.le hc0.le (hS w hwball) hGb).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (add_nonneg hE₁0 hE₂0)) hS0) (Real.exp_nonneg _)
  obtain ⟨χ, hχs, hχI, hχ1, hχsupp, hχB, hχd⟩ := hcut w R
  have h3 : ‖f w - ∫ x in ball w R, (χ x : ℂ) * G x‖ * Real.exp (-φ w)
      ≤ E₁ * S * Real.exp (-c * R) :=
    norm_sub_setIntegral_cutoff_le hκ hC₀ hB hP₁ (min_le_left _ _) hlarge hS0
      (hpow₁ R (by linarith)) (hkey φ hφ · · · w) hf hS hχs hχ1 hχsupp hχB hχd
  -- the error made in replacing the cut-off by the ball
  have h4 : ‖∫ x in ball w R, ((χ x : ℂ) - 1) * G x‖ * Real.exp (-φ w)
      ≤ E₂ * S * Real.exp (-c * R) := by
    refine (norm_setIntegral_cutoff_sub_one_le (by linarith : (0 : ℝ) < R) (Real.exp_pos _) hS0
      hC₁.le hc₁.le hGb hχI hχ1).trans ?_
    have h5 := hpow₂ R (by linarith)
    have h6 : Real.exp (-c₁ * (R - 2))
        = Real.exp (c₁ * 2) * Real.exp (-(c₁ / 2) * R) * Real.exp (-(c₁ / 2) * R) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have h7 : Real.exp (-(c₁ / 2) * R) ≤ Real.exp (-c * R) := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg ?_) (by linarith))
      exact min_le_right _ _
    calc S * (C₁ * Real.exp (-c₁ * (R - 2))) * (R ^ d * V)
        = C₁ * V * (R ^ d * Real.exp (-(c₁ / 2) * R)) * Real.exp (c₁ * 2) * S *
            Real.exp (-(c₁ / 2) * R) := by rw [h6]; ring
      _ ≤ C₁ * V * P₂ * Real.exp (c₁ * 2) * S * Real.exp (-c * R) := by gcongr
      _ = E₂ * S * Real.exp (-c * R) := by rw [hE₂]
  have hsum : f w - ∫ z in ball w R, G z = (f w - ∫ x in ball w R, (χ x : ℂ) * G x)
      + ∫ x in ball w R, ((χ x : ℂ) - 1) * G x := by
    have hχG : IntegrableOn (fun x ↦ (χ x : ℂ) * G x) (ball w R) :=
      (((continuous_ofReal.comp hχs.continuous).mul hGc).continuousOn.integrableOn_compact
        (isCompact_closedBall w R)).mono_set ball_subset_closedBall
    simp only [sub_mul, one_mul]
    rw [integral_sub hχG hGi]
    ring
  calc ‖f w - ∫ z in ball w R, G z‖ * Real.exp (-φ w)
      ≤ ‖f w - ∫ x in ball w R, (χ x : ℂ) * G x‖ * Real.exp (-φ w)
        + ‖∫ x in ball w R, ((χ x : ℂ) - 1) * G x‖ * Real.exp (-φ w) := by
        rw [hsum, ← add_mul]
        exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_nonneg _)
    _ ≤ E₁ * S * Real.exp (-c * R) + E₂ * S * Real.exp (-c * R) := add_le_add h3 h4
    _ = (E₁ + E₂) * S * Real.exp (-c * R) := by ring
    _ ≤ (E₁ + E₂ + E₃) * S * Real.exp (-c * R) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right hE₃0.le) hS0) (Real.exp_nonneg _)

end SD
