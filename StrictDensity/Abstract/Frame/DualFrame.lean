/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Abstract.Dual
public import StrictDensity.Abstract.Frame.Series

/-!
# The localized dual frame and the reproducing kernel

A localized frame of a closed subspace of `L²` has a localized dual frame and a localized
reproducing kernel (Section 7.2): the structure `IsLocFrame` and its existence. Used by
`StrictDensity.Abstract.Frame`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- A localized frame `F`, a localized dual frame `G` and the reproducing kernel `K` of the space
that they span, all with the same envelope. -/
structure IsLocFrame (Γ : Set E) (Θ : E → ℝ≥0∞) (F G : Γ → E → ℂ) (K : E → E → ℂ) : Prop where
  relativelySeparated : IsRelativelySeparated Γ
  amalgamNorm_lt_top : amalgamNorm Θ < ∞
  continuous_left : ∀ γ, Continuous (F γ)
  continuous_right : ∀ γ, Continuous (G γ)
  norm_left_le : ∀ γ x, ‖F γ x‖ₑ ≤ Θ (x - γ)
  norm_right_le : ∀ γ x, ‖G γ x‖ₑ ≤ Θ (x - γ)
  norm_kernel_le : ∀ x z, ‖K x z‖ₑ ≤ Θ (x - z)
  kernel_eq : ∀ x z, K x z = ∑' γ, F γ x * conj (G γ z)
  kernel_eq' : ∀ x z, K x z = ∑' γ, G γ x * conj (F γ z)
  reproduces_left : ∀ γ x, F γ x = ∫ z, K x z * F γ z
  reproduces_right : ∀ γ x, G γ x = ∫ z, K x z * G γ z

/-- The synthesis of coefficients in `ℓ²` against a localized system of elements of `L²`
converges in `L²`, to the class of the pointwise sum. -/
private theorem hasSum_smul_of_locFamily {J : Type*} {N : ℕ} {y : J → E} {Θ : E → ℝ≥0∞}
    {φ : J → E → ℂ} (h : IsLocFamily N y Θ φ) (hφ : ∀ j, Continuous (φ j))
    (k : J → Lp ℂ 2 (volume : Measure E)) (hkφ : ∀ j, k j =ᵐ[volume] φ j) {d : J → ℂ}
    (hd : (lpE 2 fun j ↦ ‖d j‖ₑ) < ∞) {M : ℝ≥0} (hdM : ∀ j, ‖d j‖ₑ ≤ M) :
    ∃ S : Lp ℂ 2 (volume : Measure E),
      HasSum (fun j ↦ d j • k j) S ∧ S =ᵐ[volume] fun x ↦ ∑' j, d j * φ j x := by
  classical
  have := h.relSep.countable
  obtain ⟨C, hC⟩ := exists_schur_sup1 h.norm_lt_top N
  have h2 : (1 : ℝ≥0∞) ≤ 2 := one_le_two
  have hcont : Continuous fun x ↦ ∑' j, d j * φ j x := h.continuous_tsum hφ hdM
  have hmem : MemLp (fun x ↦ ∑' j, d j * φ j x) 2 volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
    refine (eLpNorm_mono_eNorm (g := fun x ↦ ∑' j, sup1 Θ (x - y j) * ‖d j‖ₑ)
      hcont.aestronglyMeasurable fun x ↦ ?_).trans_lt ?_
    · rw [eNorm_eq_self]
      exact h.enorm_tsum_le d x
    · exact ((hC y h.relSep 2 h2).1 _).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hd)
  refine ⟨hmem.toLp _, ?_, hmem.coeFn_toLp⟩
  have htail : Tendsto (fun s : Finset J ↦
      (C : ℝ≥0∞) * (∑' j : {j // j ∉ s}, ‖d j‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have hfin : ∑' j, ‖d j‖ₑ ^ (2 : ℝ) ≠ ∞ := by
      rw [lpE, ite_eq_right (ENNReal.ofNat_ne_top (n := 2))] at hd
      simp only [ENNReal.toReal_ofNat] at hd
      exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 hd).ne
    have h0 := (ENNReal.tendsto_tsum_compl_atTop_zero hfin).ennrpow_const (1 / 2 : ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h0
    have h1 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h0 (Or.inr ENNReal.coe_ne_top)
    rwa [mul_zero] at h1
  have hbound : ∀ s : Finset J, ‖(∑ j ∈ s, d j • k j) - hmem.toLp _‖ₑ ≤
      (C : ℝ≥0∞) * (∑' j : {j // j ∉ s}, ‖d j‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    intro s
    set e : J → ℂ := fun j ↦ if j ∈ s then 0 else d j with he
    have heM : ∀ j, ‖e j‖ₑ ≤ M := fun j ↦ by
      simp only [he]
      split_ifs
      · simp
      · exact hdM j
    have hsum : ∀ᵐ x, ((∑ j ∈ s, d j • k j : Lp ℂ 2 (volume : Measure E)) : E → ℂ) x =
        ∑ j ∈ s, d j * φ j x := by
      have h1 : ∀ᵐ x, ∀ j ∈ s, ((d j • k j : Lp ℂ 2 (volume : Measure E)) : E → ℂ) x =
          d j * φ j x := by
        rw [eventually_all_finset]
        intro j _
        filter_upwards [Lp.coeFn_smul (d j) (k j), hkφ j] with x h1 h2
        rw [h1, Pi.smul_apply, h2, smul_eq_mul]
      filter_upwards [Lp.coeFn_finsetSum s fun j ↦ d j • k j, h1] with x h2 h3
      rw [h2, Finset.sum_apply]
      exact Finset.sum_congr rfl h3
    have hae : ((∑ j ∈ s, d j • k j - hmem.toLp _ : Lp ℂ 2 (volume : Measure E)) : E → ℂ)
        =ᵐ[volume] fun x ↦ -∑' j, e j * φ j x := by
      filter_upwards [Lp.coeFn_sub (∑ j ∈ s, d j • k j) (hmem.toLp _), hsum, hmem.coeFn_toLp]
        with x h1 h2 h3
      have h4 : (∑' j, e j * φ j x) = (∑' j, d j * φ j x) - ∑ j ∈ s, d j * φ j x := by
        have hs : Summable fun j ↦ if j ∈ s then d j * φ j x else 0 :=
          summable_of_ne_finset_zero (s := s) fun j hj ↦ ite_eq_right hj
        have hf : ∑' j, (if j ∈ s then d j * φ j x else 0) = ∑ j ∈ s, d j * φ j x := by
          rw [tsum_eq_sum (s := s) fun j hj ↦ ite_eq_right hj]
          exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left hj
        rw [← hf, ← (h.summable hdM x).tsum_sub hs]
        refine tsum_congr fun j ↦ ?_
        simp only [he]
        split_ifs <;> simp
      rw [h1, Pi.sub_apply, h2, h3, h4, neg_sub]
    have hcont' : Continuous fun x ↦ ∑' j, e j * φ j x := h.continuous_tsum hφ heM
    rw [Lp.eNorm_def, eLpNorm_congr_ae hae]
    refine (eLpNorm_mono_eNorm (g := fun x ↦ ∑' j, sup1 Θ (x - y j) * ‖e j‖ₑ)
      hcont'.neg.aestronglyMeasurable fun x ↦ ?_).trans ?_
    · rw [Pi.neg_apply, eNorm_neg, eNorm_eq_self]
      exact h.enorm_tsum_le e x
    refine ((hC y h.relSep 2 h2).1 _).trans (mul_le_mul' le_rfl (le_of_eq ?_))
    rw [lpE, ite_eq_right (ENNReal.ofNat_ne_top (n := 2))]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    refine Eq.trans ?_ (tsum_subtype {j | j ∉ s} fun j ↦ ‖d j‖ₑ ^ (2 : ℝ)).symm
    refine tsum_congr fun j ↦ ?_
    by_cases hj : j ∈ s <;> simp [he, hj]
  rw [HasSum, SummationFilter.unconditional_filter, tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail (fun _ ↦ zero_le)
    fun s ↦ ?_
  rw [edist_dist, dist_eq_norm, ofReal_norm]
  exact hbound s

/-- Integration of a function of `L²` against an absolutely convergent combination of the
conjugates of a localized system. -/
private theorem integral_tsum_mul_conj {J : Type*} {N : ℕ} {y : J → E} {Θ : E → ℝ≥0∞}
    {φ : J → E → ℂ} (h : IsLocFamily N y Θ φ) (hφ : ∀ j, Continuous (φ j)) (g : J → ℂ)
    (hg : ∑' j, ‖g j‖ₑ ≠ ∞) {f : E → ℂ} (hf : MemLp f 2 volume) :
    ∫ z, (∑' j, g j * conj (φ j z)) * f z = ∑' j, g j * ∫ z, f z * conj (φ j z) := by
  have := h.relSep.countable
  have h2 : (1 : ℝ≥0∞) ≤ 2 := one_le_two
  have hm : ∀ j, AEStronglyMeasurable (fun z ↦ g j * (f z * conj (φ j z))) volume := fun j ↦
    (hf.aestronglyMeasurable.mul
      (Complex.continuous_conj.comp (hφ j)).aestronglyMeasurable).const_mul _
  have hfin : ∑' j, ∫⁻ z, ‖g j * (f z * conj (φ j z))‖ₑ ≠ ∞ := by
    obtain ⟨C, hC⟩ := exists_schur_sup1 h.norm_lt_top N
    have h3 := (hC y h.relSep 2 h2).2 (fun z ↦ ‖f z‖ₑ) hf.aestronglyMeasurable.eNorm
    have hfn : eLpNorm (fun z ↦ ‖f z‖ₑ) 2 volume < ∞ := by
      rw [eLpNorm_eNorm _ hf.aestronglyMeasurable]
      exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).1 hf
    set T : ℝ≥0∞ := lpE 2 fun j ↦ ∫⁻ z, sup1 Θ (z - y j) * ‖f z‖ₑ
    have hT : T < ∞ := h3.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfn)
    refine ne_top_of_le_ne_top (b := (∑' j, ‖g j‖ₑ) * T) (ENNReal.mul_ne_top hg hT.ne) ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun j ↦ ?_
    have h4 : (∫⁻ z, ‖g j * (f z * conj (φ j z))‖ₑ) = ‖g j‖ₑ * ∫⁻ z, ‖f z * conj (φ j z)‖ₑ := by
      simp only [eNorm_mul (g j)]
      exact lintegral_const_mul' _ _ eNorm_ne_top
    rw [h4]
    refine mul_le_mul' le_rfl (le_trans (lintegral_mono fun z ↦ ?_)
      (le_lpE h2 (fun j ↦ ∫⁻ z, sup1 Θ (z - y j) * ‖f z‖ₑ) j))
    rw [eNorm_mul, RCLike.eNorm_conj, mul_comm]
    exact mul_le_mul' (h.le_sup1' j z) le_rfl
  calc ∫ z, (∑' j, g j * conj (φ j z)) * f z = ∫ z, ∑' j, g j * (f z * conj (φ j z)) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [← tsum_mul_right]
        exact tsum_congr fun j ↦ by ring
    _ = ∑' j, ∫ z, g j * (f z * conj (φ j z)) := integral_tsum hm hfin
    _ = ∑' j, g j * ∫ z, f z * conj (φ j z) :=
        tsum_congr fun j ↦ integral_const_mul _ _

/-- For a hermitian bounded matrix `B`, the dual system `G_γ = ∑ i, B i γ F_i` may be put on
either side of the kernel `∑ γ, F_γ(x) conj G_γ(z)`. -/
private theorem tsum_mul_conj_dual_comm {J X : Type*} (F : J → X → ℂ) (B : J → J → ℂ)
    (hB : ∀ i j, B j i = conj (B i j)) {C : ℝ≥0} (hBC : ∀ i j, ‖B i j‖ₑ ≤ C)
    (hF : ∀ x, ∑' γ, ‖F γ x‖ₑ ≠ ∞) (x z : X) :
    ∑' γ, F γ x * conj (∑' i, B i γ * F i z) = ∑' γ, (∑' i, B i γ * F i x) * conj (F γ z) := by
  have hs : Summable (fun q : J × J ↦ F q.1 x * B q.1 q.2 * conj (F q.2 z)) := by
    refine Summable.of_eNorm (ne_top_of_le_ne_top (b := (C : ℝ≥0∞) *
      ((∑' γ, ‖F γ x‖ₑ) * ∑' γ, ‖F γ z‖ₑ)) (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top (hF x) (hF z))) ?_)
    rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, tsum_prod']
    refine tsum_le_tsum fun i ↦ ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun j ↦ ?_
    rw [eNorm_mul, eNorm_mul, RCLike.eNorm_conj, mul_comm ‖F i x‖ₑ, mul_assoc]
    exact mul_le_mul' (hBC i j) le_rfl
  calc ∑' γ, F γ x * conj (∑' i, B i γ * F i z)
      = ∑' γ, ∑' i, F γ x * B γ i * conj (F i z) := by
        refine tsum_congr fun γ ↦ ?_
        rw [Complex.conj_tsum, ← tsum_mul_left]
        exact tsum_congr fun i ↦ by rw [map_mul, ← hB, mul_assoc]
    _ = ∑' i, ∑' γ, F γ x * B γ i * conj (F i z) :=
        (Summable.tsum_comm (f := fun i j ↦ F i x * B i j * conj (F j z)) hs).symm
    _ = ∑' i, (∑' γ, B γ i * F γ x) * conj (F i z) := by
        refine tsum_congr fun i ↦ ?_
        rw [← tsum_mul_right]
        exact tsum_congr fun γ ↦ by rw [mul_comm (F γ x)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- The inner product with an element of `L²` with a representative `φ`. -/
private theorem inner_eq_integral_mul_conj {a : Lp ℂ 2 (volume : Measure E)} {φ : E → ℂ}
    (ha : a =ᵐ[volume] φ) (f : Lp ℂ 2 (volume : Measure E)) :
    inner ℂ a f = ∫ x, f x * conj (φ x) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ha] with x hx
  rw [RCLike.inner_apply, hx]

/-- The expansion of the elements of `V` in the frame, with bounded coefficients, and the value of
the integral operator of the kernel `∑ G_γ(x) conj F_γ(z)` on them. -/
private theorem exists_coeff_of_mem {V : Submodule ℂ (Lp ℂ 2 (volume : Measure E))}
    (hVc : IsClosed (V : Set (Lp ℂ 2 (volume : Measure E)))) {Γ : Set E} {Θ W₁ : E → ℝ≥0∞}
    {N : ℕ} {F : Γ → E → ℂ} (hF : IsLocFamily N ((↑) : Γ → E) Θ F) (hFc : ∀ γ, Continuous (F γ))
    (k : Γ → V) (hkae : ∀ γ, ((k γ : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume] F γ)
    (hW₁ : amalgamNorm W₁ < ∞) {B : Γ → Γ → ℂ} (hBle : ∀ i j, ‖B i j‖ₑ ≤ W₁ ((i : E) - j))
    (hsummable : ∀ g f : V,
      Summable fun q : Γ × Γ ↦ inner ℂ g (k q.1) * B q.1 q.2 * inner ℂ (k q.2) f)
    (hrepr : ∀ g f : V,
      inner ℂ g f = ∑' q : Γ × Γ, inner ℂ g (k q.1) * B q.1 q.2 * inner ℂ (k q.2) f)
    {G : Γ → E → ℂ} (hG : ∀ γ x, G γ x = ∑' i, B i γ * F i x)
    (hGfin : ∀ x, ∑' γ, ‖G γ x‖ₑ ≠ ∞) {f : Lp ℂ 2 (volume : Measure E)} (hf : f ∈ V)
    (hfin : ∑' γ, ‖inner ℂ (k γ : Lp ℂ 2 (volume : Measure E)) f‖ₑ ^ 2 < ∞) :
    ∃ d : Γ → ℂ, (∃ M : ℝ≥0, ∀ i, ‖d i‖ₑ ≤ M) ∧
      (∀ x, ∫ z, (∑' γ, G γ x * conj (F γ z)) * f z = ∑' i, d i * F i x) ∧
      f =ᵐ[volume] fun x ↦ ∑' i, d i * F i x := by
  classical
  have hN := hF.relSep
  have := hN.countable
  have : CompleteSpace V := hVc.completeSpace_coe
  have hFsum : ∀ x, ∑' γ : Γ, ‖F γ x‖ₑ ≠ ∞ := fun x ↦ by
    have := hF.tsum_enorm_ne_top (c := fun _ ↦ 1) (M := 1) (fun _ ↦ by simp) x
    simpa using this
  set a : Γ → ℂ := fun j ↦ inner ℂ (k j : Lp ℂ 2 (volume : Measure E)) f with ha
  set d : Γ → ℂ := fun i ↦ ∑' j, B i j * a j with hd
  have h2 : (1 : ℝ≥0∞) ≤ 2 := one_le_two
  have haf : (lpE 2 fun j ↦ ‖a j‖ₑ) < ∞ := by
    rw [lpE, ite_eq_right (ENNReal.ofNat_ne_top (n := 2))]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    exact hfin
  have haM : ∀ j, ‖a j‖ₑ ≤ lpE 2 fun j ↦ ‖a j‖ₑ := fun j ↦
    le_lpE h2 (fun j ↦ ‖a j‖ₑ) j
  obtain ⟨CS, hCS⟩ := exists_lpE_tsum_sub_le hW₁ N
  have hdf : (lpE 2 fun i ↦ ‖d i‖ₑ) < ∞ := by
    refine lt_of_le_of_lt (b := CS * lpE 2 fun j ↦ ‖a j‖ₑ) ?_
      (ENNReal.mul_lt_top ENNReal.coe_lt_top haf)
    refine le_trans (lpE_mono fun i ↦ ?_)
      (hCS ((↑) : Γ → E) ((↑) : Γ → E) hN hN 2 h2 fun j ↦ ‖a j‖ₑ)
    refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun j ↦ ?_)
    rw [eNorm_mul]
    exact mul_le_mul' (hBle i j) le_rfl
  set M : ℝ≥0 := (lpE 2 fun i ↦ ‖d i‖ₑ).toNNReal with hMdef
  have hdM : ∀ i, ‖d i‖ₑ ≤ M := fun i ↦ by
    rw [hMdef, ENNReal.coe_toNNReal hdf.ne]
    exact le_lpE h2 (fun i ↦ ‖d i‖ₑ) i
  refine ⟨d, ⟨M, hdM⟩, fun x ↦ ?_, ?_⟩
  · have h1 : ∫ z, (∑' γ, G γ x * conj (F γ z)) * f z = ∑' γ, G γ x * a γ := by
      simp only [ha, inner_eq_integral_mul_conj (hkae _)]
      exact integral_tsum_mul_conj hF hFc (fun γ ↦ G γ x) (hGfin x) (Lp.memLp f)
    obtain ⟨CB, hCB⟩ := exists_tsum_sub_bounds hW₁ N
    have hrow : ∀ i : Γ, ∑' γ : Γ, ‖B i γ‖ₑ * ‖a γ‖ₑ ≤ CB * lpE 2 fun j ↦ ‖a j‖ₑ := fun i ↦ by
      refine (tsum_le_tsum fun γ ↦ mul_le_mul' (hBle i γ) (haM γ)).trans ?_
      rw [ENNReal.tsum_mul_right]
      exact mul_le_mul' ((hCB _ _ hN hN).1 i) le_rfl
    have hfin : ∑' i : Γ, ‖F i x‖ₑ * ∑' γ : Γ, ‖B i γ‖ₑ * ‖a γ‖ₑ ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := (∑' i : Γ, ‖F i x‖ₑ) * (CB * lpE 2 fun j ↦ ‖a j‖ₑ))
        (ENNReal.mul_ne_top (hFsum x) (ENNReal.mul_ne_top ENNReal.coe_ne_top haf.ne)) ?_
      rw [← ENNReal.tsum_mul_right]
      exact tsum_le_tsum fun i ↦ mul_le_mul' le_rfl (hrow i)
    have h2 := tsum_mul_tsum_assoc (fun i ↦ F i x) B a hfin
    rw [h1]
    calc ∑' γ, G γ x * a γ = ∑' γ, (∑' i, F i x * B i γ) * a γ :=
          tsum_congr fun γ ↦ by
            simp only [hG, mul_comm (B _ γ)]
      _ = ∑' i, F i x * d i := h2.symm
      _ = ∑' i, d i * F i x := tsum_congr fun i ↦ mul_comm _ _
  · obtain ⟨S, hS, hSae⟩ := hasSum_smul_of_locFamily hF hFc
      (fun γ ↦ (k γ : Lp ℂ 2 (volume : Measure E))) hkae hdf hdM
    have hSV : S ∈ V := hVc.mem_of_tendsto hS (Eventually.of_forall fun s ↦
      V.sum_mem fun i _ ↦ V.smul_mem _ (k i).property)
    have hSf : (⟨S, hSV⟩ : V) = ⟨f, hf⟩ := by
      refine ext_inner_left ℂ fun g ↦ ?_
      have h1 : HasSum (fun i ↦ inner ℂ (g : Lp ℂ 2 (volume : Measure E))
          (d i • (k i : Lp ℂ 2 (volume : Measure E))))
          (inner ℂ (g : Lp ℂ 2 (volume : Measure E)) S) := hS.mapL (innerSL ℂ (g : Lp ℂ 2 _))
      rw [Submodule.coe_inner, ← h1.tsum_eq, hrepr g ⟨f, hf⟩, (hsummable g ⟨f, hf⟩).tsum_prod]
      refine tsum_congr fun i ↦ ?_
      rw [inner_smul_right]
      simp only [hd]
      rw [← tsum_mul_right]
      refine tsum_congr fun j ↦ ?_
      simp only [ha, Submodule.coe_inner]
      ring
    rw [← Subtype.mk.inj hSf]
    exact hSae

/-- The Gram matrix of a localized system of elements of `L²` is localized. -/
private theorem exists_gram_envelope {J : Type*} {N : ℕ} {y : J → E} {Θ : E → ℝ≥0∞}
    {φ : J → E → ℂ} (h : IsLocFamily N y Θ φ) (k : J → Lp ℂ 2 (volume : Measure E))
    (hkae : ∀ j, k j =ᵐ[volume] φ j) :
    ∃ W : E → ℝ≥0∞, amalgamNorm W < ∞ ∧ ∀ i j, ‖inner ℂ (k i) (k j)‖ₑ ≤ W (y i - y j) := by
  obtain ⟨W, hW, hcomp⟩ :=
    exists_lintegral_mul_le (E := E) (amalgamNorm_neg_lt_top h.norm_lt_top) h.norm_lt_top
  refine ⟨W, hW, fun i j ↦ ?_⟩
  rw [inner_eq_integral_mul_conj (hkae i)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans ?_ (hcomp (y i) (y j)))
  refine lintegral_mono_ae ?_
  filter_upwards [hkae j] with x hx
  rw [eNorm_mul, RCLike.eNorm_conj, hx, mul_comm]
  refine mul_le_mul' (le_trans ?_ (le_sup1 _ _)) ((h.le j x).trans (le_sup1 _ _))
  simpa only [neg_sub] using h.le i x

/-- A function of the frame that is reproduced almost everywhere is reproduced everywhere. -/
private theorem reproduces_of_coeff {J : Type*} {N : ℕ} {y : J → E} {Θ : E → ℝ≥0∞}
    {φ : J → E → ℂ} (h : IsLocFamily N y Θ φ) (hφ : ∀ j, Continuous (φ j)) {K : E → E → ℂ} (j : J)
    {a : E → ℂ} (ha : a =ᵐ[volume] φ j) (hae : ∀ᵐ x, a x = ∫ z, K x z * a z) {d : J → ℂ}
    {M : ℝ≥0} (hdM : ∀ i, ‖d i‖ₑ ≤ M) (hd : ∀ x, ∫ z, K x z * a z = ∑' i, d i * φ i x) (x : E) :
    φ j x = ∫ z, K x z * φ j z := by
  have h1 : ∀ x, ∫ z, K x z * φ j z = ∫ z, K x z * a z := fun x ↦ by
    refine integral_congr_ae ?_
    filter_upwards [ha] with z hz
    rw [hz]
  have h2 : (fun x ↦ ∫ z, K x z * φ j z) = fun x ↦ ∑' i, d i * φ i x :=
    funext fun x ↦ (h1 x).trans (hd x)
  have h3 : φ j =ᵐ[volume] fun x ↦ ∫ z, K x z * φ j z := by
    filter_upwards [hae, ha] with x hx hx'
    rw [← hx', hx, h1]
  have h4 : Continuous fun x ↦ ∫ z, K x z * φ j z := by
    rw [h2]
    exact h.continuous_tsum hφ hdM
  exact congrFun ((Continuous.ae_eq_iff_eq volume (hφ j) h4).1 h3) x

/-- The canonical dual frame of a localized frame is localized. -/
theorem IsLocalizedFrame.exists_isLocFrame {V : Submodule ℂ (Lp ℂ 2 (volume : Measure E))}
    {Γ : Set E} {Θ : E → ℝ≥0∞} {F : Γ → E → ℂ} (h : IsLocalizedFrame V Γ Θ F) :
    ∃ (Θ' : E → ℝ≥0∞) (G : Γ → E → ℂ) (K : E → E → ℂ), IsLocFrame Γ Θ' F G K ∧
      ∀ f ∈ V, ∀ᵐ x, f x = ∫ z, K x z * f z := by
  classical
  obtain ⟨N, hN⟩ := isRelativelySeparated_iff.1 h.relativelySeparated
  have := hN.countable
  have hΘ := h.amalgamNorm_lt_top
  have : CompleteSpace V := h.isClosed.completeSpace_coe
  choose hm hmV using h.mem
  set k : Γ → V := fun γ ↦ ⟨(hm γ).toLp (F γ), hmV γ⟩
  have hkae : ∀ γ, ((k γ : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume] F γ :=
    fun γ ↦ (hm γ).coeFn_toLp
  have hF : IsLocFamily N ((↑) : Γ → E) Θ F := ⟨hN, hΘ, h.norm_le⟩
  -- the Gram matrix is localized
  have hinner : ∀ (γ : Γ) (f : Lp ℂ 2 (volume : Measure E)),
      inner ℂ (k γ : Lp ℂ 2 (volume : Measure E)) f = ∫ x, f x * conj (F γ x) := fun γ f ↦
    inner_eq_integral_mul_conj (hkae γ) f
  obtain ⟨W₀, hW₀, hgram₀⟩ := exists_gram_envelope hF
    (fun γ ↦ (k γ : Lp ℂ 2 (volume : Measure E))) hkae
  have hgram : ∀ i j : Γ, ‖inner ℂ (k i) (k j)‖ₑ ≤ W₀ ((i : E) - j) := hgram₀
  have hΘn : amalgamNorm (fun t ↦ Θ (-t)) < ∞ := amalgamNorm_neg_lt_top hΘ
  obtain ⟨A, B₀, hA, hframe⟩ := h.frame
  have hlow : ∀ f : V, ENNReal.ofReal (A * ‖f‖ ^ 2) ≤ ∑' γ, ‖inner ℂ (k γ) f‖ₑ ^ 2 := by
    intro f
    refine (hframe f f.property).1.trans_eq (tsum_congr fun γ ↦ ?_)
    rw [Submodule.coe_inner, hinner]
  obtain ⟨W₁, hW₁, hM⟩ := exists_localized_pseudoinverse (E := E) hW₀ N hA
  obtain ⟨B, hBle, hBsym, -, hsummable, hrepr⟩ := hM ((↑) : Γ → E) hN k hgram hlow
  obtain ⟨C₁, hC₁⟩ := exists_forall_le_of_amalgamNorm_lt_top hW₁
  have hBM : ∀ i j, ‖B i j‖ₑ ≤ C₁ := fun i j ↦ (hBle i j).trans (hC₁ _)
  -- the dual frame and the kernel
  set G : Γ → E → ℂ := fun γ x ↦ ∑' i, B i γ * F i x
  set K : E → E → ℂ := fun x z ↦ ∑' γ, F γ x * conj (G γ z)
  obtain ⟨W₂, hW₂, hcomp₂⟩ := exists_tsum_mul_le (E := E) hΘ hW₁ N
  have hGle : ∀ γ x, ‖G γ x‖ₑ ≤ W₂ (x - γ) := by
    intro γ x
    refine eNorm_tsum_le_tsum_eNorm.trans (le_trans (tsum_le_tsum fun i ↦ ?_)
      (hcomp₂ _ hN x (γ : E)))
    rw [eNorm_mul, mul_comm]
    exact mul_le_mul' (h.norm_le i x) (hBle i γ)
  have hGc : ∀ γ, Continuous (G γ) := fun γ ↦
    hF.continuous_tsum h.continuous (c := fun i ↦ B i γ) fun i ↦ hBM i γ
  have hGfam : IsLocFamily N ((↑) : Γ → E) W₂ G := ⟨hN, hW₂, hGle⟩
  obtain ⟨W₃, hW₃, hcomp₃⟩ := exists_tsum_mul_le (E := E) hW₂ hΘn N
  have hKterm : ∀ x z, ∑' γ : Γ, ‖F γ x * conj (G γ z)‖ₑ ≤ W₃ (z - x) := by
    intro x z
    refine le_trans (tsum_le_tsum fun γ ↦ ?_) (hcomp₃ _ hN z x)
    rw [eNorm_mul, RCLike.eNorm_conj, mul_comm]
    refine mul_le_mul' (hGle γ z) ?_
    simpa only [neg_sub] using h.norm_le γ x
  have hKle : ∀ x z, ‖K x z‖ₑ ≤ W₃ (z - x) := fun x z ↦
    eNorm_tsum_le_tsum_eNorm.trans (hKterm x z)
  -- the double series
  have hFsum : ∀ x, ∑' γ : Γ, ‖F γ x‖ₑ ≠ ∞ := fun x ↦ by
    have := hF.tsum_enorm_ne_top (c := fun _ ↦ 1) (M := 1) (fun _ ↦ by simp) x
    simpa using this
  have hKeq' : ∀ x z, K x z = ∑' γ, G γ x * conj (F γ z) :=
    fun x z ↦ tsum_mul_conj_dual_comm F B hBsym hBM hFsum x z
  have hKc : ∀ x, Continuous fun z ↦ K x z := by
    intro x
    obtain ⟨C, hC⟩ := exists_forall_le_of_amalgamNorm_lt_top hΘ
    have h1 : Continuous fun z ↦ ∑' γ, conj (F γ x) * G γ z :=
      hGfam.continuous_tsum hGc (c := fun γ ↦ conj (F γ x)) (M := C) fun γ ↦ by
        rw [RCLike.eNorm_conj]
        exact (h.norm_le γ x).trans (hC _)
    have h2 : (fun z ↦ K x z) = fun z ↦ conj (∑' γ, conj (F γ x) * G γ z) := by
      funext z
      rw [Complex.conj_tsum]
      exact tsum_congr fun γ ↦ by rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [h2]
    exact Complex.continuous_conj.comp h1
  -- the integral operator with kernel `K`
  have hKint : ∀ x, Integrable fun z ↦ K x z := by
    intro x
    refine ⟨(hKc x).aestronglyMeasurable, ?_⟩
    refine (lintegral_mono fun z ↦ (hKle x z).trans (le_sup1 _ _)).trans_lt ?_
    rw [lintegral_sub_right_eq_self (sup1 W₃) x, ← amalgamNorm_eq]
    exact hW₃
  have key : ∀ f : Lp ℂ 2 (volume : Measure E), f ∈ V → ∃ d : Γ → ℂ,
      (∃ M : ℝ≥0, ∀ i, ‖d i‖ₑ ≤ M) ∧ (∀ x, ∫ z, K x z * f z = ∑' i, d i * F i x) ∧
        f =ᵐ[volume] fun x ↦ ∑' i, d i * F i x := by
    intro f hf
    have hfin : ∑' γ, ‖inner ℂ (k γ : Lp ℂ 2 (volume : Measure E)) f‖ₑ ^ 2 < ∞ := by
      refine lt_of_le_of_lt (le_of_eq (tsum_congr fun γ ↦ ?_))
        ((hframe f hf).2.trans_lt ENNReal.ofReal_lt_top)
      rw [inner_eq_integral_mul_conj (hkae γ)]
    have hGfin : ∀ x, ∑' γ, ‖G γ x‖ₑ ≠ ∞ := fun x ↦ by
      have := hGfam.tsum_enorm_ne_top (c := fun _ ↦ 1) (M := 1) (fun _ ↦ by simp) x
      simpa using this
    obtain ⟨d, hdM, h1, h2⟩ := exists_coeff_of_mem h.isClosed hF h.continuous k hkae hW₁ hBle
      hsummable hrepr (fun _ _ ↦ rfl) hGfin hf hfin
    exact ⟨d, hdM, fun x ↦ by simp only [hKeq']; exact h1 x, h2⟩
  -- conclusion
  have hae : ∀ f ∈ V, ∀ᵐ x, f x = ∫ z, K x z * f z := by
    intro f hf
    obtain ⟨d, -, h1, h2⟩ := key f hf
    filter_upwards [h2] with x hx
    rw [hx, h1]
  have hrepF : ∀ γ x, F γ x = ∫ z, K x z * F γ z := fun γ ↦ by
    obtain ⟨d, ⟨M, hdM⟩, h1, -⟩ := key _ (k γ).property
    exact reproduces_of_coeff hF h.continuous γ (hkae γ) (hae _ (k γ).property) hdM h1
  have hrepG : ∀ γ x, G γ x = ∫ z, K x z * G γ z := fun γ x ↦ by
    have h1 := hF.integral_mul_tsum h.continuous (c := fun i ↦ B i γ) (M := C₁)
      (fun i ↦ hBM i γ) (hKint x)
    refine Eq.trans ?_ h1.symm
    exact tsum_congr fun i ↦ by rw [← hrepF]
  refine ⟨fun t ↦ Θ t + W₂ t + W₃ (-t), G, K, ?_, hae⟩
  have hfin : amalgamNorm (fun t ↦ Θ t + W₂ t + W₃ (-t)) < ∞ := by
    refine (amalgamNorm_add_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
    · exact (amalgamNorm_add_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hΘ, hW₂⟩)
    · exact amalgamNorm_neg_lt_top hW₃
  refine ⟨h.relativelySeparated, hfin, h.continuous, hGc, ?_, ?_, ?_, fun x z ↦ rfl, hKeq',
    hrepF, hrepG⟩
  · exact fun γ x ↦ (h.norm_le γ x).trans (le_self_add.trans le_self_add)
  · exact fun γ x ↦ (hGle γ x).trans (le_add_self.trans le_self_add)
  · intro x z
    refine (hKle x z).trans (le_trans (le_of_eq ?_) le_add_self)
    rw [neg_sub]

end SD
