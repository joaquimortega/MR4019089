/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.KernelDecay
public import StrictDensity.Abstract.Frame
public import StrictDensity.Abstract.Density
public import StrictDensity.Abstract.WeakSets
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Weighted Fock spaces: the dictionary

The passage from `f ∈ A^p_φ` to `f e^{-φ}`, the normalized reproducing kernels `K~(·, w)` as
elements of `L²`, their decay, and the series `∑ c_λ K~(·, λ)`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ} {m M : ℝ} {φ : Cn n → ℝ} {Λ : Set (Cn n)}

/-! ### The weighted functions -/

/-- The weighted function `f e^{-φ}`. -/
def wt (φ : Cn n → ℝ) (f : Cn n → ℂ) : Cn n → ℂ := fun z ↦ f z * (Real.exp (-φ z) : ℂ)

/-- The space `V^p_φ = {g e^{-φ} : g ∈ A^p_φ}`. -/
def wtSpace (φ : Cn n → ℝ) (p : ℝ≥0∞) : Set (Cn n → ℂ) :=
  {f | ∃ g, MemFock φ p g ∧ f = wt φ g}

theorem norm_wt (f : Cn n → ℂ) (z : Cn n) : ‖wt φ f z‖ = ‖f z‖ * Real.exp (-φ z) := by
  rw [wt, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem enorm_wt (f : Cn n → ℂ) (z : Cn n) :
    ‖wt φ f z‖ₑ = ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) := by
  rw [← ofReal_norm, norm_wt]

theorem continuous_wt (hφ : Continuous φ) {f : Cn n → ℂ} (hf : Continuous f) :
    Continuous (wt φ f) :=
  hf.mul (continuous_ofReal.comp hφ.neg.rexp)

theorem fockNorm_eq_eLpNorm_wt (hφ : Continuous φ) {f : Cn n → ℂ} (hf : Continuous f)
    (p : ℝ≥0∞) : fockNorm φ p f = eLpNorm (wt φ f) p volume :=
  fockNorm_eq_eLpNorm hφ hf p

theorem seqNorm_eq_lpNorm_wt (p : ℝ≥0∞) (Λ : Set (Cn n)) (a : Cn n → ℂ) :
    seqNorm φ p Λ a = lpNorm p fun x : Λ ↦ wt φ a x :=
  seqNorm_eq_lpNorm φ p Λ a

theorem isSamplingSeq_iff_wt (hφ : Continuous φ) (p : ℝ≥0∞) (Λ : Set (Cn n)) :
    IsSamplingSeq φ p Λ ↔ IsSamplingFor (wtSpace φ p) p Λ := by
  refine exists_congr fun C ↦ ⟨fun h f hf ↦ ?_, fun h g hg ↦ ?_⟩
  · obtain ⟨g, hg, rfl⟩ := hf
    have := h g hg
    rwa [fockNorm_eq_eLpNorm_wt hφ hg.1.continuous, seqNorm_eq_lpNorm_wt] at this
  · have := h _ ⟨g, hg, rfl⟩
    rwa [fockNorm_eq_eLpNorm_wt hφ hg.1.continuous, seqNorm_eq_lpNorm_wt]

theorem isInterpolatingSeq_iff_wt (p : ℝ≥0∞) (Λ : Set (Cn n)) :
    IsInterpolatingSeq φ p Λ ↔ IsInterpolatingFor (wtSpace φ p) p Λ := by
  classical
  constructor
  · intro h a ha
    set a' : Cn n → ℂ := fun x ↦ if hx : x ∈ Λ then a ⟨x, hx⟩ * (Real.exp (φ x) : ℂ) else 0
    have ha' : (fun x : Λ ↦ wt φ a' x) = a := by
      funext x
      simp only [wt, a', dite_eq_left x.property, Subtype.coe_eta]
      rw [mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one,
        mul_one]
    obtain ⟨F, hF, hFa⟩ := h a' (by rwa [seqNorm_eq_lpNorm_wt, ha'])
    refine ⟨wt φ F, ⟨F, hF, rfl⟩, fun x ↦ ?_⟩
    rw [← congrFun ha' x]
    simp only [wt, hFa x x.property]
  · intro h a ha
    obtain ⟨f, ⟨g, hg, rfl⟩, hfa⟩ := h (fun x : Λ ↦ wt φ a x)
      (by rwa [seqNorm_eq_lpNorm_wt] at ha)
    refine ⟨g, hg, fun s hs ↦ ?_⟩
    exact mul_right_cancel₀ (ofReal_ne_zero.2 (Real.exp_ne_zero _)) (hfa ⟨s, hs⟩)

/-! ### Decay -/

/-- The exponential envelope `C e^{-c‖x‖}`. -/
def expEnv (C c : ℝ) : Cn n → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (C * Real.exp (-c * ‖x‖))

theorem amalgamNorm_expEnv_lt_top (C : ℝ) {c : ℝ} (hc : 0 < c) :
    amalgamNorm (expEnv C c : Cn n → ℝ≥0∞) < ∞ :=
  amalgamNorm_exp_lt_top C hc

/-- The exponential envelope belongs to every `L^p`, `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_exp_lt_top {c : ℝ} (hc : 0 < c) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x : Cn n ↦ Real.exp (-c * ‖x‖)) p volume < ∞ := by
  have hcont : Continuous fun x : Cn n ↦ Real.exp (-c * ‖x‖) := by fun_prop
  by_cases hp' : p = ∞
  · subst hp'
    rw [eLpNorm_exponent_top hcont.aestronglyMeasurable]
    refine eLpNormEssSup_lt_top_of_ae_bound (C := 1) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have := mul_nonneg hc.le (norm_nonneg x)
    linarith
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have ht : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp' hcont.aestronglyMeasurable]
    have h := (lintegral_le_amalgamNorm _).trans_lt
      (amalgamNorm_exp_lt_top (E := Cn n) 1 (mul_pos hc ht))
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x ↦ ?_)) h
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, one_mul]
    congr 2
    ring

/-- Bounds (10) and (11) for the normalized kernel. -/
theorem exists_normKernel_bounds (n : ℕ) {m : ℝ} (hm : 0 < m) (M : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ φ : Cn n → ℝ, IsWeight m M φ →
      (∀ z, c ≤ (normKernel φ z z).re) ∧
      ∀ z w, ‖normKernel φ z w‖ ≤ C * Real.exp (-c * ‖z - w‖) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_kernel_bounds n hm M
  refine ⟨c, C, hc, hC, fun φ hφ ↦ ⟨fun z ↦ ?_, fun z w ↦ ?_⟩⟩
  · rw [normKernel, re_mul_ofReal, show -φ z - φ z = -2 * φ z by ring]
    exact (h φ hφ).1 z
  · rw [normKernel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (h φ hφ).2 z w

theorem enorm_le_expEnv {C c : ℝ} {a : ℂ} {x : Cn n} (h : ‖a‖ ≤ C * Real.exp (-c * ‖x‖)) :
    ‖a‖ₑ ≤ expEnv C c x := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

/-! ### The normalized kernels -/

/-- The entire function `K(·, w) e^{-φ(w)}`. -/
def kfun (φ : Cn n → ℝ) (w : Cn n) : Cn n → ℂ :=
  fun z ↦ fockKernel φ z w * (Real.exp (-φ w) : ℂ)

theorem wt_kfun (w : Cn n) : wt φ (kfun φ w) = fun z ↦ normKernel φ z w := by
  funext z
  rw [wt, kfun, normKernel, mul_assoc, ← ofReal_mul, ← Real.exp_add]
  ring_nf

theorem differentiable_kfun (hφ : IsWeight m M φ) (w : Cn n) : Differentiable ℂ (kfun φ w) :=
  (differentiable_fockKernel hφ w).mul_const _

theorem continuous_normKernel (hφ : IsWeight m M φ) :
    Continuous fun q : Cn n × Cn n ↦ normKernel φ q.1 q.2 := by
  have := hφ.continuous
  have := continuous_fockKernel hφ
  unfold normKernel
  fun_prop

theorem normKernel_conj (hφ : IsWeight m M φ) (z w : Cn n) :
    normKernel φ w z = conj (normKernel φ z w) := by
  rw [normKernel, normKernel, map_mul, conj_ofReal, fockKernel_conj hφ z w]
  congr 3
  ring

/-- The class of `K~(·, w)` in `L²`. -/
def kHat (hφ : IsWeight m M φ) (w : Cn n) : Lp ℂ 2 (volume : Measure (Cn n)) :=
  (Real.exp (-φ w) : ℂ) • kerLp hφ w

theorem coeFn_kHat (hφ : IsWeight m M φ) (w : Cn n) :
    kHat hφ w =ᵐ[volume] fun z ↦ normKernel φ z w := by
  filter_upwards [Lp.coeFn_smul (Real.exp (-φ w) : ℂ) (kerLp hφ w), coeFn_kerLp hφ w] with z h₁ h₂
  rw [kHat, h₁, Pi.smul_apply, h₂, smul_eq_mul, normKernel,
    show -φ z - φ w = -φ z + -φ w by ring, Real.exp_add, ofReal_mul]
  ring

theorem kHat_mem (hφ : IsWeight m M φ) (w : Cn n) : kHat hφ w ∈ fockSubmodule φ := by
  refine ⟨kfun φ w, differentiable_kfun hφ w, ?_⟩
  filter_upwards [coeFn_kHat hφ w] with z h
  exact h.trans (congrFun (wt_kfun w) z).symm

/-- `⟪K~_w, g e^{-φ}⟫ = g(w) e^{-φ(w)}` for `g ∈ A²_φ`. -/
theorem inner_kHat (hφ : IsWeight m M φ) {g : Cn n → ℂ} (hg : MemFock φ 2 g)
    {a : Lp ℂ 2 (volume : Measure (Cn n))} (ha : a =ᵐ[volume] wt φ g) (w : Cn n) :
    inner ℂ (kHat hφ w) a = wt φ g w := by
  rw [kHat, inner_smul_left, conj_ofReal, inner_kerLp hφ hg ha w, wt, mul_comm]

/-- The elements of `V²_φ` are the classes of `g e^{-φ}` with `g ∈ A²_φ`. -/
theorem exists_memFock_of_mem_fockSubmodule (hφ : Continuous φ)
    {a : Lp ℂ 2 (volume : Measure (Cn n))} (ha : a ∈ fockSubmodule φ) :
    ∃ g, MemFock φ 2 g ∧ a =ᵐ[volume] wt φ g := by
  obtain ⟨g, hg, hga⟩ := ha
  exact ⟨g, memFock_two_of_memLp hφ hg ((Lp.memLp a).ae_eq hga), hga⟩

theorem memFock_two_kfun (hφ : IsWeight m M φ) (w : Cn n) : MemFock φ 2 (kfun φ w) := by
  refine memFock_two_of_memLp hφ.continuous (differentiable_kfun hφ w) ?_
  change MemLp (wt φ (kfun φ w)) 2 volume
  rw [wt_kfun]
  exact (Lp.memLp _).ae_eq (coeFn_kHat hφ w)

theorem inner_kHat_kHat (hφ : IsWeight m M φ) (z w : Cn n) :
    inner ℂ (kHat hφ z) (kHat hφ w) = normKernel φ z w := by
  rw [inner_kHat hφ (memFock_two_kfun hφ w)
    (by rw [wt_kfun]; exact coeFn_kHat hφ w) z, wt_kfun]

/-- `K~` is idempotent. -/
theorem integral_normKernel_mul_normKernel (hφ : IsWeight m M φ) (x y : Cn n) :
    ∫ z, normKernel φ x z * normKernel φ z y = normKernel φ x y := by
  rw [← inner_kHat_kHat hφ x y, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_kHat hφ x, coeFn_kHat hφ y] with z h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply, ← normKernel_conj hφ z x, mul_comm]

/-- The norms of `K(·, w) e^{-φ(w)}` in `A^p_φ` are bounded uniformly in `w`. -/
theorem exists_fockNorm_kfun_le (n : ℕ) {m : ℝ} (hm : 0 < m) (M : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ B : ℝ≥0, ∀ φ : Cn n → ℝ, IsWeight m M φ → ∀ w, fockNorm φ p (kfun φ w) ≤ B := by
  obtain ⟨c, C, hc, -, h⟩ := exists_normKernel_bounds n hm M
  set I := eLpNorm (fun x : Cn n ↦ Real.exp (-c * ‖x‖)) p volume
  have hIt : I < ∞ := eLpNorm_exp_lt_top hc hp
  refine ⟨(‖C‖ₑ * I).toNNReal, fun φ hφ w ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_lt_top eNorm_lt_top hIt).ne,
    fockNorm_eq_eLpNorm_wt hφ.continuous (differentiable_kfun hφ w).continuous, wt_kfun]
  have hcont : Continuous fun x : Cn n ↦ Real.exp (-c * ‖x‖) := by fun_prop
  have h1 : eLpNorm (fun z ↦ normKernel φ z w) p volume ≤
      eLpNorm (C • fun z : Cn n ↦ Real.exp (-c * ‖z - w‖)) p volume := by
    refine eLpNorm_mono_real ?_ fun z ↦ (h φ hφ).2 z w
    exact ((continuous_normKernel hφ).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have h2 : eLpNorm (fun z : Cn n ↦ Real.exp (-c * ‖z - w‖)) p volume = I :=
    eLpNorm_comp_measurePreserving hcont.aestronglyMeasurable
      (measurePreserving_sub_right volume w)
  rwa [eLpNorm_const_smul, h2] at h1

theorem memFock_kfun (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : 1 ≤ p) (w : Cn n) :
    MemFock φ p (kfun φ w) := by
  obtain ⟨B, hB⟩ := exists_fockNorm_kfun_le n hφ.pos M hp
  exact ⟨differentiable_kfun hφ w, (hB φ hφ w).trans_lt ENNReal.coe_lt_top⟩

/-! ### Series of normalized kernels -/

theorem summable_exp_neg_norm_sub (hΛ : IsRelativelySeparated Λ) {c : ℝ} (hc : 0 < c)
    (z : Cn n) : Summable fun x : Λ ↦ Real.exp (-c * ‖(x : Cn n) - z‖) := by
  obtain ⟨N, hN⟩ := isRelativelySeparated_iff.1 hΛ
  obtain ⟨C, hC⟩ := exists_tsum_le (Cn n)
  have h := hC (expEnv 1 c) N _ hN z
  have hfin : ∑' x : Λ, expEnv 1 c ((x : Cn n) - z) ≠ ∞ :=
    (h.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.natCast_lt_top N)) (amalgamNorm_expEnv_lt_top 1 hc))).ne
  refine (ENNReal.summable_toReal hfin).congr fun x ↦ ?_
  rw [expEnv, one_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- A series `∑ c_λ K~(·, λ)` with bounded coefficients over a relatively separated set is
`g e^{-φ}` with `g` entire. -/
theorem exists_differentiable_tsum_normKernel (hφ : IsWeight m M φ)
    (hΛ : IsRelativelySeparated Λ) (c : Λ → ℂ) {B : ℝ} (hc : ∀ x, ‖c x‖ ≤ B) :
    ∃ g : Cn n → ℂ, Differentiable ℂ g ∧ ∀ z, ∑' x : Λ, c x * normKernel φ z x = wt φ g z := by
  obtain ⟨c₀, C, hc₀, hC, h⟩ := exists_normKernel_bounds n hφ.pos M
  set g : Cn n → ℂ := fun z ↦ ∑' x : Λ, c x * kfun φ x z with hg
  refine ⟨g, ?_, fun z ↦ ?_⟩
  swap
  · rw [wt, hg, ← tsum_mul_right]
    refine tsum_congr fun x ↦ ?_
    rw [mul_assoc]
    exact congrArg _ (congrFun (wt_kfun (x : Cn n)) z).symm
  have hunif (R : ℝ) : TendstoUniformlyOn (fun (s : Finset Λ) z ↦ ∑ x ∈ s, c x * kfun φ x z) g
      atTop (closedBall 0 R) := by
    obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : Cn n) R).exists_bound_of_continuousOn
      hφ.continuous.continuousOn
    refine tendstoUniformlyOn_tsum
      (u := fun x : Λ ↦ B * (C * Real.exp (c₀ * R) * Real.exp A *
        Real.exp (-c₀ * ‖(x : Cn n) - 0‖))) ?_ fun x z hz ↦ ?_
    · exact ((summable_exp_neg_norm_sub hΛ hc₀ 0).mul_left _).mul_left _
    have hB : 0 ≤ B := (norm_nonneg _).trans (hc x)
    rw [norm_mul]
    refine mul_le_mul (hc x) ?_ (norm_nonneg _) hB
    have h1 : ‖kfun φ x z‖ = ‖normKernel φ z x‖ * Real.exp (φ z) := by
      have h2 := norm_wt (φ := φ) (kfun φ x) z
      rw [wt_kfun] at h2
      rw [h2, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have h3 : Real.exp (-c₀ * ‖z - x‖) ≤
        Real.exp (c₀ * R) * Real.exp (-c₀ * ‖(x : Cn n) - 0‖) := by
      rw [← Real.exp_add, Real.exp_le_exp, sub_zero]
      have h4 : ‖(x : Cn n)‖ - ‖z‖ ≤ ‖z - x‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le _ _
      have h5 : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 hz
      have h6 := mul_le_mul_of_nonneg_left (show ‖(x : Cn n)‖ - R ≤ ‖z - x‖ by linarith) hc₀.le
      linarith
    have h7 : Real.exp (φ z) ≤ Real.exp A := Real.exp_le_exp.2 ((le_abs_self _).trans (hA z hz))
    rw [h1]
    calc ‖normKernel φ z x‖ * Real.exp (φ z)
        ≤ C * (Real.exp (c₀ * R) * Real.exp (-c₀ * ‖(x : Cn n) - 0‖)) * Real.exp A :=
          mul_le_mul (((h φ hφ).2 z x).trans (mul_le_mul_of_nonneg_left h3 hC.le)) h7
            (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hloc : TendstoLocallyUniformlyOn (fun (s : Finset Λ) z ↦ ∑ x ∈ s, c x * kfun φ x z) g
      atTop univ := by
    refine tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ |>.2 fun K _ hK ↦ ?_
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    exact (hunif R).mono hR
  refine differentiableOn_univ.1 (hloc.differentiableOn_of_locallyCompactSpace
    (.of_forall fun s ↦ ?_) isOpen_univ)
  exact (Differentiable.fun_sum fun (x : Λ) _ ↦
    (differentiable_kfun hφ (x : Cn n)).const_mul (c x)).differentiableOn

end SD
