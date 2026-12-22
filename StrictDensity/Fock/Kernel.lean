/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.Local
import TauCeti.Analysis.Complex.UniformLimit

/-!
# The reproducing kernel of `A²_φ`

Existence, uniqueness, symmetry, holomorphy, the extremal property of the diagonal, and the
behaviour under translations and multiplication by `e^H` (formula (20) of the paper).

## Implementation notes

`fockSubmodule φ` is closed because by the sub-mean value property convergence in `L²` of entire
`g_k e^{-φ}` gives locally uniform convergence of `g_k`. The kernel is given by the Riesz theorem.
All its properties follow from `K(z, w) = ⟨K_z e^{-φ}, K_w e^{-φ}⟩`; in particular joint continuity
follows from the continuity of `w ↦ K_w e^{-φ}`, which is obtained from the Schwarz lemma.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

/-! ### The weighted functions `f e^{-φ}` in `L²` -/

private lemma continuous_mul_exp_neg {φ : Cn n → ℝ} (hφ : Continuous φ) {f : Cn n → ℂ}
    (hf : Continuous f) : Continuous fun z ↦ f z * (Real.exp (-φ z) : ℂ) :=
  hf.mul (continuous_ofReal.comp hφ.neg.rexp)

/-- `f ∈ A²_φ` gives `f e^{-φ} ∈ L²`. -/
theorem memLp_two_of_memFock {φ : Cn n → ℝ} (hφ : Continuous φ) {f : Cn n → ℂ}
    (hf : MemFock φ 2 f) : MemLp (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) 2 volume := by
  have h := hf.2
  rw [fockNorm_eq_eLpNorm hφ hf.1.continuous] at h
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 h

/-- An entire `f` with `f e^{-φ} ∈ L²` belongs to `A²_φ`. -/
theorem memFock_two_of_memLp {φ : Cn n → ℝ} (hφ : Continuous φ) {f : Cn n → ℂ}
    (hf : Differentiable ℂ f)
    (h : MemLp (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) 2 volume) : MemFock φ 2 f := by
  refine ⟨hf, ?_⟩
  rw [fockNorm_eq_eLpNorm hφ hf.continuous]
  exact h.eLpNorm_lt_top

/-- A continuous `f` is determined by the almost everywhere class of `f e^{-φ}`. -/
private lemma eq_of_ae_mul_exp_neg {φ : Cn n → ℝ} {f g : Cn n → ℂ} (hf : Continuous f)
    (hg : Continuous g)
    (h : (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) =ᵐ[volume]
      fun z ↦ g z * (Real.exp (-φ z) : ℂ)) : f = g :=
  Measure.eq_of_ae_eq (h.mono fun _ hz ↦
    mul_right_cancel₀ (ofReal_ne_zero.2 (Real.exp_ne_zero _)) hz) hf hg

private lemma integrand_eq (φ : Cn n → ℝ) (f g : Cn n → ℂ) (z : Cn n) :
    g z * (Real.exp (-φ z) : ℂ) * conj (f z * (Real.exp (-φ z) : ℂ)) =
      g z * conj (f z) * (Real.exp (-2 * φ z) : ℂ) := by
  rw [show -2 * φ z = -φ z + -φ z by ring, Real.exp_add, map_mul, conj_ofReal, ofReal_mul]
  ring

/-- The inner product in `L²` of the classes of `f e^{-φ}` and `g e^{-φ}`. -/
theorem inner_eq_integral_of_ae {φ : Cn n → ℝ} {f g : Cn n → ℂ}
    {a b : Lp ℂ 2 (volume : Measure (Cn n))}
    (ha : a =ᵐ[volume] fun z ↦ f z * (Real.exp (-φ z) : ℂ))
    (hb : b =ᵐ[volume] fun z ↦ g z * (Real.exp (-φ z) : ℂ)) :
    inner ℂ a b = ∫ z, g z * conj (f z) * (Real.exp (-2 * φ z) : ℂ) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ha, hb] with z h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply, integrand_eq]

private lemma integral_self_eq (φ : Cn n → ℝ) (f : Cn n → ℂ) :
    ∫ z, f z * conj (f z) * (Real.exp (-2 * φ z) : ℂ) =
      ((∫ z, ‖f z‖ ^ 2 * Real.exp (-2 * φ z) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  congr 1 with z
  rw [mul_conj', ofReal_mul, ofReal_pow]

/-- The norm in `L²` of the class of `f e^{-φ}`. -/
theorem norm_sq_eq_integral_of_ae {φ : Cn n → ℝ} {f : Cn n → ℂ}
    {a : Lp ℂ 2 (volume : Measure (Cn n))}
    (ha : a =ᵐ[volume] fun z ↦ f z * (Real.exp (-φ z) : ℂ)) :
    ‖a‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 * Real.exp (-2 * φ z) := by
  have h := inner_eq_integral_of_ae ha ha
  rw [inner_self_eq_norm_sq_to_K, integral_self_eq] at h
  exact ofReal_injective (by rw [ofReal_pow]; exact h)

/-- Point evaluations are bounded on `A²_φ`. -/
theorem exists_norm_le_exp_mul_norm {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Cn n → ℂ, Differentiable ℂ g →
      ∀ a : Lp ℂ 2 (volume : Measure (Cn n)),
        a =ᵐ[volume] (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) →
          ∀ z, ‖g z‖ ≤ C * Real.exp (φ z) * ‖a‖ := by
  obtain ⟨C, hC⟩ := exists_submean n M (r := 1) (p := 2) one_pos two_pos
  refine ⟨√C, Real.sqrt_nonneg _, fun g hg a ha z ↦ ?_⟩
  have hF : MemLp (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) 2 volume := (Lp.memLp a).ae_eq ha
  have hle : ∫⁻ w in ball z 1, ENNReal.ofReal (‖g w‖ * Real.exp (-φ w)) ^ (2 : ℝ) ≤
      ENNReal.ofReal (‖a‖ ^ 2) := by
    refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    have h1 : ‖a‖ₑ = eLpNorm (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) 2 volume := by
      rw [Lp.eNorm_def, eLpNorm_congr_ae ha]
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, h1,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hF.aestronglyMeasurable, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_one]
    congr 1 with w
    rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (Real.exp_pos _).le]
  have h := (hC m φ hφ g z hg.differentiableOn).trans (mul_le_mul_right hle _)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) two_pos.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity), Real.rpow_two] at h
  have h' : ‖g z‖ * Real.exp (-φ z) ≤ √C * ‖a‖ := by
    have := Real.le_sqrt_of_sq_le h
    rwa [Real.sqrt_mul C.coe_nonneg, Real.sqrt_sq (norm_nonneg a)] at this
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h'
  linarith [show √C * ‖a‖ * Real.exp (φ z) = √C * Real.exp (φ z) * ‖a‖ by ring]

/-- `V²_φ` is closed in `L²`. -/
theorem isClosed_fockSubmodule {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) :
    IsClosed (fockSubmodule φ : Set (Lp ℂ 2 (volume : Measure (Cn n)))) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_exp_mul_norm hφ
  refine IsSeqClosed.isClosed fun u a hu hua ↦ ?_
  choose g hg hgu using hu
  have hbd (i j : ℕ) (z : Cn n) : ‖g i z - g j z‖ ≤ C * Real.exp (φ z) * ‖u i - u j‖ := by
    refine hC _ ((hg i).sub (hg j)) (u i - u j) ?_ z
    filter_upwards [Lp.coeFn_sub (u i) (u j), hgu i, hgu j] with x h h₁ h₂
    rw [h, Pi.sub_apply, h₁, h₂, Pi.sub_apply, sub_mul]
  have hunif (R : ℝ) : UniformCauchySeqOn g atTop (closedBall 0 R) := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Cn n) R).exists_bound_of_continuousOn
      hφ.continuous.continuousOn
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
    have hD : (0 : ℝ) < C * Real.exp B + 1 := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hua.cauchySeq (ε / (C * Real.exp B + 1))
      (div_pos hε hD)
    refine ⟨N, fun i hi j hj z hz ↦ ?_⟩
    have h1 := hN i hi j hj
    rw [dist_eq_norm, lt_div_iff₀ hD] at h1
    rw [dist_eq_norm]
    refine (hbd i j z).trans_lt (lt_of_le_of_lt ?_ h1)
    rw [mul_comm ‖u i - u j‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have : Real.exp (φ z) ≤ Real.exp B :=
      Real.exp_le_exp.2 ((le_abs_self _).trans (hB z hz))
    exact (mul_le_mul_of_nonneg_left this hC0).trans (le_add_of_nonneg_right zero_le_one)
  have hcau (z : Cn n) : CauchySeq fun k ↦ g k z :=
    (hunif ‖z‖).cauchySeq (mem_closedBall_zero_iff.2 le_rfl)
  choose f hf using fun z ↦ cauchySeq_tendsto_of_complete (hcau z)
  have hloc : TendstoLocallyUniformlyOn g f atTop univ := by
    refine tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ |>.2 fun K _ hK ↦ ?_
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    exact ((hunif R).tendstoUniformlyOn_of_tendsto fun z _ ↦ hf z).mono hR
  have hfd : Differentiable ℂ f := differentiableOn_univ.1
    (hloc.differentiableOn_of_locallyCompactSpace
      (.of_forall fun k ↦ (hg k).differentiableOn) isOpen_univ)
  refine ⟨f, hfd, ?_⟩
  obtain ⟨σ, hσ, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hua).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.2 hgu] with z h₁ h₂
  refine tendsto_nhds_unique h₁ ?_
  simp only [h₂]
  exact ((hf z).comp hσ.tendsto_atTop).mul_const _

theorem exists_isReproducingKernel {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) :
    ∃ K, IsReproducingKernel φ K := by
  obtain ⟨C, -, hC⟩ := exists_norm_le_exp_mul_norm hφ
  set V := fockSubmodule φ
  have : CompleteSpace V := (isClosed_fockSubmodule hφ).completeSpace_coe
  have hmem (h : V) : ∃ g : Cn n → ℂ, Differentiable ℂ g ∧
      (h : Lp ℂ 2 (volume : Measure (Cn n))) =ᵐ[volume] fun z ↦ g z * (Real.exp (-φ z) : ℂ) :=
    h.property
  choose rep hrd hrep using hmem
  have huniq (h : V) (g : Cn n → ℂ) (hg : Continuous g)
      (hgh : (h : Lp ℂ 2 (volume : Measure (Cn n))) =ᵐ[volume]
        fun z ↦ g z * (Real.exp (-φ z) : ℂ)) : rep h = g :=
    eq_of_ae_mul_exp_neg (hrd h).continuous hg ((hrep h).symm.trans hgh)
  have hadd (a b : V) : rep (a + b) = rep a + rep b := by
    refine huniq _ _ ((hrd a).add (hrd b)).continuous ?_
    filter_upwards [Lp.coeFn_add (a : Lp ℂ 2 (volume : Measure (Cn n))) b, hrep a, hrep b]
      with x h h₁ h₂
    rw [Submodule.coe_add, h, Pi.add_apply, h₁, h₂, Pi.add_apply, add_mul]
  have hsmul (c : ℂ) (a : V) : rep (c • a) = c • rep a := by
    refine huniq _ _ ((hrd a).const_smul c).continuous ?_
    filter_upwards [Lp.coeFn_smul c (a : Lp ℂ 2 (volume : Measure (Cn n))), hrep a] with x h h₁
    rw [Submodule.coe_smul, h, Pi.smul_apply, h₁, Pi.smul_apply, smul_mul_assoc]
  let ev (w : Cn n) : V →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun h ↦ rep h w
      map_add' := fun a b ↦ by rw [hadd]; rfl
      map_smul' := fun c a ↦ by rw [hsmul]; rfl }
    (C * Real.exp (φ w)) fun h ↦ hC (rep h) (hrd h) _ (hrep h) w
  let k (w : Cn n) : V := (InnerProductSpace.toDual ℂ V).symm (ev w)
  have hk (w : Cn n) (h : V) : inner ℂ (k w) h = rep h w := by
    simp only [k, InnerProductSpace.toDual_symm_apply]
    rfl
  refine ⟨fun z w ↦ rep (k w) z, fun w ↦ ?_, fun f hf w ↦ ?_⟩
  · exact memFock_two_of_memLp hφ.continuous (hrd _) ((Lp.memLp _).ae_eq (hrep (k w)))
  · have hF := memLp_two_of_memFock hφ.continuous hf
    let h : V := ⟨hF.toLp _, f, hf.1, hF.coeFn_toLp⟩
    have h1 : rep h = f := huniq h f hf.1.continuous hF.coeFn_toLp
    rw [← congrFun h1 w, ← hk w h, Submodule.coe_inner]
    exact inner_eq_integral_of_ae (hrep (k w)) hF.coeFn_toLp

theorem IsReproducingKernel.eq {φ : Cn n → ℝ} (hφ : Continuous φ) {K K' : Cn n → Cn n → ℂ}
    (h : IsReproducingKernel φ K) (h' : IsReproducingKernel φ K') : K = K' := by
  funext z w
  set f : Cn n → ℂ := fun z ↦ K z w - K' z w with hfdef
  have hK := memLp_two_of_memFock hφ (h.memFock w)
  have hK' := memLp_two_of_memFock hφ (h'.memFock w)
  have hfd : Differentiable ℂ f := (h.memFock w).1.sub (h'.memFock w).1
  have hF : MemLp (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) 2 volume :=
    (hK.sub hK').ae_eq (.of_forall fun x ↦ by simp [hfdef, sub_mul])
  have hf := memFock_two_of_memLp hφ hfd hF
  have h1 := h.reproduces f hf w
  have h2 := h'.reproduces f hf w
  rw [← inner_eq_integral_of_ae hK.coeFn_toLp hF.coeFn_toLp] at h1
  rw [← inner_eq_integral_of_ae hK'.coeFn_toLp hF.coeFn_toLp] at h2
  have hsub : hF.toLp _ = hK.toLp _ - hK'.toLp _ := by
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (.of_forall fun x ↦ by simp [hfdef, sub_mul])
  have h0 : inner ℂ (hF.toLp _) (hF.toLp _) = (0 : ℂ) := by
    nth_rw 1 [hsub]
    rw [inner_sub_left, ← h1, ← h2, sub_self]
  rw [inner_self_eq_zero] at h0
  have : f = 0 := by
    refine eq_of_ae_mul_exp_neg (φ := φ) hfd.continuous continuous_const ?_
    have := hF.coeFn_toLp
    rw [h0] at this
    filter_upwards [this, Lp.coeFn_zero ℂ 2 (volume : Measure (Cn n))] with x h₁ h₂
    rw [← h₁, h₂]
    simp
  exact sub_eq_zero.1 (congrFun this z)

theorem isReproducingKernel_fockKernel {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) :
    IsReproducingKernel φ (fockKernel φ) := by
  have h := exists_isReproducingKernel hφ
  rw [fockKernel, dite_eq_left h]
  exact h.choose_spec

section

variable {m M : ℝ} {φ : Cn n → ℝ}

/-- `K_w e^{-φ} ∈ L²`. -/
theorem memLp_fockKernel (hφ : IsWeight m M φ) (w : Cn n) :
    MemLp (fun z ↦ fockKernel φ z w * (Real.exp (-φ z) : ℂ)) 2 volume :=
  memLp_two_of_memFock hφ.continuous ((isReproducingKernel_fockKernel hφ).memFock w)

/-- The class of `K_w e^{-φ}` in `L²`. -/
def kerLp (hφ : IsWeight m M φ) (w : Cn n) : Lp ℂ 2 (volume : Measure (Cn n)) :=
  (memLp_fockKernel hφ w).toLp _

/-- The representative of `kerLp`. -/
theorem coeFn_kerLp (hφ : IsWeight m M φ) (w : Cn n) :
    kerLp hφ w =ᵐ[volume] fun z ↦ fockKernel φ z w * (Real.exp (-φ z) : ℂ) :=
  (memLp_fockKernel hφ w).coeFn_toLp

/-- The reproducing formula in `L²`: `⟨K_w e^{-φ}, f e^{-φ}⟩ = f(w)`. -/
theorem inner_kerLp (hφ : IsWeight m M φ) {f : Cn n → ℂ} (hf : MemFock φ 2 f)
    {a : Lp ℂ 2 (volume : Measure (Cn n))}
    (ha : a =ᵐ[volume] fun z ↦ f z * (Real.exp (-φ z) : ℂ)) (w : Cn n) :
    inner ℂ (kerLp hφ w) a = f w := by
  rw [inner_eq_integral_of_ae (coeFn_kerLp hφ w) ha]
  exact ((isReproducingKernel_fockKernel hφ).reproduces f hf w).symm

/-- `⟨K_z e^{-φ}, K_w e^{-φ}⟩ = K(z, w)`. -/
theorem inner_kerLp_kerLp (hφ : IsWeight m M φ) (z w : Cn n) :
    inner ℂ (kerLp hφ z) (kerLp hφ w) = fockKernel φ z w :=
  inner_kerLp hφ ((isReproducingKernel_fockKernel hφ).memFock w) (coeFn_kerLp hφ w) z

theorem fockKernel_conj (hφ : IsWeight m M φ) (z w : Cn n) :
    fockKernel φ w z = conj (fockKernel φ z w) := by
  rw [← inner_kerLp_kerLp hφ, ← inner_kerLp_kerLp hφ, inner_conj_symm]

theorem differentiable_fockKernel (hφ : IsWeight m M φ) (w : Cn n) :
    Differentiable ℂ fun z ↦ fockKernel φ z w :=
  ((isReproducingKernel_fockKernel hφ).memFock w).1

/-- `w ↦ K_w e^{-φ}` is continuous into `L²`. -/
theorem continuous_kerLp (hφ : IsWeight m M φ) : Continuous (kerLp hφ) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_exp_mul_norm hφ
  refine continuous_iff_continuousAt.2 fun w₀ ↦ ?_
  obtain ⟨B, hB⟩ := (isCompact_closedBall w₀ 2).exists_bound_of_continuousOn
    hφ.continuous.continuousOn
  set L := 2 * (C * Real.exp B) with hL
  have : 0 ≤ L := by positivity
  have hlip : ∀ w ∈ ball w₀ 1, ‖kerLp hφ w - kerLp hφ w₀‖ ≤ L * ‖w - w₀‖ := by
    intro w hw
    set g : Cn n → ℂ := fun z ↦ fockKernel φ z w - fockKernel φ z w₀ with hg
    set d := kerLp hφ w - kerLp hφ w₀ with hd
    have hgd : Differentiable ℂ g :=
      (differentiable_fockKernel hφ w).sub (differentiable_fockKernel hφ w₀)
    have hdg : d =ᵐ[volume] fun z ↦ g z * (Real.exp (-φ z) : ℂ) := by
      filter_upwards [Lp.coeFn_sub (kerLp hφ w) (kerLp hφ w₀), coeFn_kerLp hφ w,
        coeFn_kerLp hφ w₀] with x h h₁ h₂
      rw [h, Pi.sub_apply, h₁, h₂, hg, sub_mul]
    have hbound : ∀ x ∈ ball w₀ 2, ‖g x‖ ≤ C * Real.exp B * ‖d‖ := fun x hx ↦ by
      refine (hC g hgd d hdg x).trans ?_
      gcongr
      exact (le_abs_self _).trans (hB x (ball_subset_closedBall hx))
    have hsw : dist (g w) (g w₀) ≤ L * ‖d‖ * ‖w - w₀‖ := by
      have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := g) (c := w₀) (z := w)
        (R₁ := 1) (R₂ := L * ‖d‖) hgd.differentiableOn (fun x hx ↦ ?_) hw
      · rwa [div_one, dist_eq_norm w] at h
      · rw [mem_closedBall, dist_eq_norm]
        refine (norm_sub_le _ _).trans ?_
        have h1 := hbound x (ball_subset_ball one_le_two hx)
        have h2 := hbound w₀ (mem_ball_self two_pos)
        rw [hL]
        linarith
    have hsq : ‖d‖ ^ 2 ≤ L * ‖w - w₀‖ * ‖d‖ := by
      have h1 : inner ℂ d d = g w - g w₀ := by
        have hgm : MemFock φ 2 g :=
          memFock_two_of_memLp hφ.continuous hgd ((Lp.memLp d).ae_eq hdg)
        nth_rw 1 [hd]
        rw [inner_sub_left, inner_kerLp hφ hgm hdg, inner_kerLp hφ hgm hdg]
      have h2 : ‖d‖ ^ 2 = ‖g w - g w₀‖ := by
        rw [← h1, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
      rw [h2, ← dist_eq_norm]
      exact hsw.trans_eq (by ring)
    rcases (norm_nonneg d).eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · exact le_of_mul_le_mul_right (by rwa [← sq]) h0
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun w ↦ L * ‖w - w₀‖) (𝓝 w₀) (𝓝 0) := by
    have : Continuous fun w : Cn n ↦ L * ‖w - w₀‖ := by fun_prop
    simpa using this.tendsto w₀
  exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (eventually_of_mem (ball_mem_nhds w₀ one_pos) hlip) hlim

theorem continuous_fockKernel (hφ : IsWeight m M φ) :
    Continuous fun q : Cn n × Cn n ↦ fockKernel φ q.1 q.2 := by
  simp only [← inner_kerLp_kerLp hφ]
  exact ((continuous_kerLp hφ).comp continuous_fst).inner
    ((continuous_kerLp hφ).comp continuous_snd)

/-- `K(z, z) = ‖K_z‖²`. -/
theorem fockKernel_self (hφ : IsWeight m M φ) (z : Cn n) :
    fockKernel φ z z = ((∫ w, ‖fockKernel φ w z‖ ^ 2 * Real.exp (-2 * φ w) : ℝ) : ℂ) := by
  rw [← integral_self_eq, ← inner_eq_integral_of_ae (coeFn_kerLp hφ z) (coeFn_kerLp hφ z),
    inner_kerLp_kerLp]

/-- The extremal property of the diagonal. -/
theorem sq_norm_le_fockKernel (hφ : IsWeight m M φ) {f : Cn n → ℂ} (hf : MemFock φ 2 f)
    (z : Cn n) :
    ‖f z‖ ^ 2 ≤ (fockKernel φ z z).re * ∫ w, ‖f w‖ ^ 2 * Real.exp (-2 * φ w) := by
  have hF := memLp_two_of_memFock hφ.continuous hf
  have h := norm_inner_le_norm (𝕜 := ℂ) (kerLp hφ z) (hF.toLp _)
  rw [inner_kerLp hφ hf hF.coeFn_toLp] at h
  rw [fockKernel_self hφ, ofReal_re, ← norm_sq_eq_integral_of_ae (coeFn_kerLp hφ z),
    ← norm_sq_eq_integral_of_ae hF.coeFn_toLp, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Translation and change of gauge of a weight. -/
theorem IsWeight_translate (hφ : IsWeight m M φ) (ζ : Cn n) {H : Cn n → ℂ}
    (hH : Differentiable ℂ H) : IsWeight m M fun z ↦ φ (z - ζ) + (H z).re := by
  have hHs : ContDiff ℝ 2 fun z ↦ (H z).re :=
    Complex.reCLM.contDiff.comp
      ((hH.contDiff_of_finiteDimensional (n := 2)).restrict_scalars ℝ)
  have hHa (z : Cn n) : AnalyticAt ℂ H z :=
    (hH.contDiff_of_finiteDimensional (n := (⊤ : WithTop ℕ∞))).contDiffAt.analyticAt
  have hcont : Continuous fun z ↦ φ (z - ζ) + (H z).re :=
    (hφ.continuous.comp (continuous_id.sub continuous_const)).add hHs.continuous
  -- the pluriharmonic term drops out and the other one is translated
  have key (χ : Cn n → ℝ) (hχ : IsTest univ χ) (v : Cn n) :
      ∫ z, (φ (z - ζ) + (H z).re) * levi χ z v =
        ∫ z, φ z * levi (fun y ↦ χ (y - -ζ)) z v := by
    have h1 : Integrable fun z ↦ φ (z - ζ) * levi χ z v :=
      integrable_mul_levi (hφ.continuous.comp
        (continuous_id.sub continuous_const)).locallyIntegrable hχ v
    have h2 : Integrable fun z ↦ (H z).re * levi χ z v :=
      integrable_mul_levi hHs.continuous.locallyIntegrable hχ v
    have h3 : ∫ z, (H z).re * levi χ z v = 0 := by
      rw [integral_mul_levi isOpen_univ hHs.contDiffOn hχ v]
      simp [levi_re_eq_zero (hHa _)]
    simp only [add_mul]
    rw [integral_add h1 h2, h3, add_zero,
      ← integral_add_right_eq_self (fun z ↦ φ (z - ζ) * levi χ z v) ζ]
    simp only [add_sub_cancel_right]
    congr 1 with x
    rw [levi_comp_sub, sub_neg_eq_add]
  have hint (χ : Cn n → ℝ) : ∫ z, χ (z - -ζ) = ∫ z, χ z := integral_sub_right_eq_self χ (-ζ)
  refine ⟨hcont, hφ.pos, fun χ hχ h0 v ↦ ?_, fun χ hχ h0 v ↦ ?_⟩
  · rw [key χ hχ, ← hint χ]
    exact hφ.le_integral _ (hχ.comp_sub_univ _) (fun z ↦ h0 _) v
  · rw [key χ hχ, ← hint χ]
    exact hφ.integral_le _ (hχ.comp_sub_univ _) (fun z ↦ h0 _) v

/-! ### The isometry `f ↦ e^H f(· - ζ)` -/

private lemma norm_exp_mul_mul_exp (φ : Cn n → ℝ) (ζ : Cn n) (H f : Cn n → ℂ) (z : Cn n) :
    ‖cexp (H z) * f (z - ζ)‖ * Real.exp (-(φ (z - ζ) + (H z).re)) =
      ‖f (z - ζ)‖ * Real.exp (-φ (z - ζ)) := by
  rw [norm_mul, Complex.norm_exp, neg_add, Real.exp_add, Real.exp_neg (H z).re]
  field_simp

private lemma eLpNorm_comp_sub (g : Cn n → ℝ) (p : ℝ≥0∞) (ζ : Cn n) :
    eLpNorm (fun z ↦ g (z - ζ)) p volume = eLpNorm g p volume := by
  have h := (MeasurableEquiv.subRight ζ).measurableEmbedding.eLpNorm_map_measure
    (g := g) (p := p) (μ := volume)
  rw [show Measure.map (MeasurableEquiv.subRight ζ) volume = (volume : Measure (Cn n)) from
    map_sub_right_eq_self volume ζ] at h
  exact h.symm

/-- `f ↦ e^H f(· - ζ)` is an isometry between the spaces of the two weights. -/
theorem fockNorm_exp_mul_comp_sub (φ : Cn n → ℝ) (p : ℝ≥0∞) (ζ : Cn n)
    (H f : Cn n → ℂ) :
    fockNorm (fun x ↦ φ (x - ζ) + (H x).re) p (fun z ↦ cexp (H z) * f (z - ζ)) =
      fockNorm φ p f := by
  unfold fockNorm
  simp only [norm_exp_mul_mul_exp]
  split_ifs with hp
  · exact (Equiv.subRight ζ).iSup_comp
      (g := fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)))
  · exact eLpNorm_comp_sub (fun z ↦ ‖f z‖ * Real.exp (-φ z)) p ζ

private lemma differentiable_exp_mul_comp_sub (ζ : Cn n) {H f : Cn n → ℂ}
    (hH : Differentiable ℂ H) (hf : Differentiable ℂ f) :
    Differentiable ℂ fun z ↦ cexp (H z) * f (z - ζ) :=
  hH.cexp.mul (hf.comp (differentiable_id.sub_const ζ))

/-- `e^H f(· - ζ)` is in the space of the translated weight iff `f` is in that of `φ`. -/
theorem memFock_exp_mul_comp_sub_iff (φ : Cn n → ℝ) (p : ℝ≥0∞) (ζ : Cn n)
    {H f : Cn n → ℂ} (hH : Differentiable ℂ H) (hf : Differentiable ℂ f) :
    MemFock (fun x ↦ φ (x - ζ) + (H x).re) p (fun z ↦ cexp (H z) * f (z - ζ)) ↔
      MemFock φ p f := by
  simp only [MemFock, fockNorm_exp_mul_comp_sub, hf, differentiable_exp_mul_comp_sub ζ hH hf]

/-- Every entire `F` is of the form `e^H f(· - ζ)` with `f` entire. -/
theorem exists_eq_exp_mul_comp_sub (ζ : Cn n) {H F : Cn n → ℂ} (hH : Differentiable ℂ H)
    (hF : Differentiable ℂ F) :
    ∃ f : Cn n → ℂ, Differentiable ℂ f ∧ F = fun z ↦ cexp (H z) * f (z - ζ) := by
  refine ⟨fun z ↦ cexp (-H (z + ζ)) * F (z + ζ),
    (hH.comp (differentiable_id.add_const ζ)).neg.cexp.mul
      (hF.comp (differentiable_id.add_const ζ)), funext fun z ↦ ?_⟩
  simp only [sub_add_cancel]
  rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- Formula (20): the kernel of a translated weight. -/
theorem fockKernel_translate (hφ : IsWeight m M φ) (ζ : Cn n) {H : Cn n → ℂ}
    (hH : Differentiable ℂ H) (z w : Cn n) :
    fockKernel (fun x ↦ φ (x - ζ) + (H x).re) z w =
      cexp (H z) * conj (cexp (H w)) * fockKernel φ (z - ζ) (w - ζ) := by
  have hψ := IsWeight_translate hφ ζ hH
  have hK := isReproducingKernel_fockKernel hφ
  have h : IsReproducingKernel (fun x ↦ φ (x - ζ) + (H x).re)
      (fun z w ↦ cexp (H z) * conj (cexp (H w)) * fockKernel φ (z - ζ) (w - ζ)) := by
    refine ⟨fun w ↦ ?_, fun F hF w ↦ ?_⟩
    · have h1 : MemFock φ 2 fun x ↦ conj (cexp (H w)) * fockKernel φ x (w - ζ) := by
        have hm := hK.memFock (w - ζ)
        refine memFock_two_of_memLp hφ.continuous (hm.1.const_mul _) ?_
        exact ((memLp_two_of_memFock hφ.continuous hm).const_mul (conj (cexp (H w)))).ae_eq
          (.of_forall fun x ↦ (mul_assoc _ _ _).symm)
      have h2 := (memFock_exp_mul_comp_sub_iff φ 2 ζ hH h1.1).2 h1
      simpa only [mul_assoc] using h2
    · obtain ⟨f, hf, rfl⟩ := exists_eq_exp_mul_comp_sub ζ hH hF.1
      rw [memFock_exp_mul_comp_sub_iff φ 2 ζ hH hf] at hF
      have hint : ∫ x, cexp (H x) * f (x - ζ) *
            conj (cexp (H x) * conj (cexp (H w)) * fockKernel φ (x - ζ) (w - ζ)) *
            (Real.exp (-2 * (φ (x - ζ) + (H x).re)) : ℂ) =
          cexp (H w) * ∫ x, f (x - ζ) * conj (fockKernel φ (x - ζ) (w - ζ)) *
            (Real.exp (-2 * φ (x - ζ)) : ℂ) := by
        rw [← integral_const_mul]
        congr 1 with x
        have h1 : cexp (H x) * conj (cexp (H x)) * (Real.exp (-2 * (H x).re) : ℂ) = 1 := by
          rw [mul_conj', Complex.norm_exp, ← ofReal_pow, ← ofReal_mul, sq, ← Real.exp_add,
            ← Real.exp_add]
          ring_nf
          simp
        rw [mul_add, Real.exp_add, ofReal_mul]
        simp only [map_mul, conj_conj]
        linear_combination (cexp (H w) * f (x - ζ) * conj (fockKernel φ (x - ζ) (w - ζ)) *
          (Real.exp (-2 * φ (x - ζ)) : ℂ)) * h1
      rw [hint, integral_sub_right_eq_self (fun x ↦ f x * conj (fockKernel φ x (w - ζ)) *
        (Real.exp (-2 * φ x) : ℂ)) ζ, ← hK.reproduces f hF]
  exact congrFun₂ ((isReproducingKernel_fockKernel hψ).eq hψ.continuous h) z w

theorem norm_normKernel_translate (hφ : IsWeight m M φ) (ζ : Cn n) {H : Cn n → ℂ}
    (hH : Differentiable ℂ H) (z w : Cn n) :
    ‖normKernel (fun x ↦ φ (x - ζ) + (H x).re) z w‖ = ‖normKernel φ (z - ζ) (w - ζ)‖ := by
  simp only [normKernel, fockKernel_translate hφ ζ hH, norm_mul, RCLike.norm_conj,
    Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [mul_right_comm, ← Real.exp_add, ← Real.exp_add, mul_comm]
  congr 2
  ring

/-- A multiple of a weight is a weight. -/
theorem IsWeight_const_mul (hφ : IsWeight m M φ) {t : ℝ} (ht : 0 < t) :
    IsWeight (t * m) (t * M) fun z ↦ t * φ z := by
  refine ⟨hφ.continuous.const_mul t, mul_pos ht hφ.pos, fun χ hχ h0 v ↦ ?_,
    fun χ hχ h0 v ↦ ?_⟩
  · simp only [mul_assoc, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hφ.le_integral χ hχ h0 v)
      ht.le
  · simp only [mul_assoc, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hφ.integral_le χ hχ h0 v)
      ht.le

theorem IsWeight_mono (hφ : IsWeight m M φ) {m' M' : ℝ} (hm' : 0 < m') (hm : m' ≤ m)
    (hM : M ≤ M') : IsWeight m' M' φ := by
  refine ⟨hφ.continuous, hm', fun χ hχ h0 v ↦ ?_, fun χ hχ h0 v ↦ ?_⟩
  · have : 0 ≤ ∫ z, χ z := integral_nonneg h0
    exact le_trans (by gcongr) (hφ.le_integral χ hχ h0 v)
  · have : 0 ≤ ∫ z, χ z := integral_nonneg h0
    exact (hφ.integral_le χ hχ h0 v).trans (by gcongr)

/-- `f ↦ e^H f(· - ζ)` preserves the norms of the traces on a set and its translate. -/
theorem seqNorm_exp_mul_comp_sub (φ : Cn n → ℝ) (p : ℝ≥0∞) (ζ : Cn n)
    (H f : Cn n → ℂ) (Λ : Set (Cn n)) :
    seqNorm (fun x ↦ φ (x - ζ) + (H x).re) p ((fun a ↦ a + ζ) '' Λ)
        (fun z ↦ cexp (H z) * f (z - ζ)) =
      seqNorm φ p Λ f := by
  unfold seqNorm
  simp only [norm_exp_mul_mul_exp]
  split_ifs with hp
  · simp only [iSup_image, add_sub_cancel_right]
  · congr 1
    rw [tsum_image (fun s ↦ ENNReal.ofReal (‖f (s - ζ)‖ * Real.exp (-φ (s - ζ))) ^ p.toReal)
      (add_left_injective ζ).injOn]
    simp only [add_sub_cancel_right]

/-- Multiplication by `e^H` and translation preserve sampling sets. -/
theorem isSamplingSeq_translate_iff (ζ : Cn n) {H : Cn n → ℂ} (hH : Differentiable ℂ H)
    (φ : Cn n → ℝ) (p : ℝ≥0∞) (Λ : Set (Cn n)) :
    IsSamplingSeq (fun x ↦ φ (x - ζ) + (H x).re) p ((fun a ↦ a + ζ) '' Λ) ↔
      IsSamplingSeq φ p Λ := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun f hf ↦ ?_⟩
    have h := hC _ ((memFock_exp_mul_comp_sub_iff φ p ζ hH hf.1).2 hf)
    rwa [fockNorm_exp_mul_comp_sub, seqNorm_exp_mul_comp_sub] at h
  · rintro ⟨C, hC⟩
    refine ⟨C, fun F hF ↦ ?_⟩
    obtain ⟨f, hf, rfl⟩ := exists_eq_exp_mul_comp_sub ζ hH hF.1
    rw [memFock_exp_mul_comp_sub_iff φ p ζ hH hf] at hF
    rw [fockNorm_exp_mul_comp_sub, seqNorm_exp_mul_comp_sub]
    exact hC f hF

/-- Multiplication by `e^H` and translation preserve interpolating sets. -/
theorem isInterpolatingSeq_translate_iff (ζ : Cn n) {H : Cn n → ℂ} (hH : Differentiable ℂ H)
    (φ : Cn n → ℝ) (p : ℝ≥0∞) (Λ : Set (Cn n)) :
    IsInterpolatingSeq (fun x ↦ φ (x - ζ) + (H x).re) p ((fun a ↦ a + ζ) '' Λ) ↔
      IsInterpolatingSeq φ p Λ := by
  constructor
  · intro h a ha
    obtain ⟨F, hF, hFa⟩ := h (fun z ↦ cexp (H z) * a (z - ζ))
      (by rwa [seqNorm_exp_mul_comp_sub])
    obtain ⟨f, hf, rfl⟩ := exists_eq_exp_mul_comp_sub ζ hH hF.1
    rw [memFock_exp_mul_comp_sub_iff φ p ζ hH hf] at hF
    refine ⟨f, hF, fun s hs ↦ ?_⟩
    have h1 := hFa _ (mem_image_of_mem _ hs)
    simp only [add_sub_cancel_right] at h1
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) h1
  · intro h b hb
    have hba : b = fun z ↦ cexp (H z) * (cexp (-H (z - ζ + ζ)) * b (z - ζ + ζ)) := by
      funext z
      rw [sub_add_cancel, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
        one_mul]
    set a : Cn n → ℂ := fun z ↦ cexp (-H (z + ζ)) * b (z + ζ)
    change b = fun z ↦ cexp (H z) * a (z - ζ) at hba
    rw [hba, seqNorm_exp_mul_comp_sub] at hb
    obtain ⟨f, hf, hfa⟩ := h a hb
    refine ⟨_, (memFock_exp_mul_comp_sub_iff φ p ζ hH hf.1).2 hf, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [hba]
    simp only [add_sub_cancel_right, hfa s hs]

end

end SD
