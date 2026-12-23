/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Abstract.Frame.DualFrame
public import StrictDensity.Abstract.Frame.Wiener
public import StrictDensity.Abstract.Frame.Duality

/-!
# Localizable reproducing kernel Hilbert spaces

Wiener's lemma for the range of an idempotent (Theorem 7.1), the localized dual frame and the
reproducing kernel of a localizable space, the spaces `V^p` (Section 7.2), and the universality of
sampling and interpolating sets (Theorem 7.5).

## Implementation notes

* Theorem 7.1 and the pointwise estimate `SD.exists_envelope_range` are in `Frame/Wiener.lean`, the
  structure `IsLocFrame` and its existence in `Frame/DualFrame.lean`, series of localized functions
  in `Frame/Series.lean`, the duality of `ℓ^p` and `ℓ^q` in `Frame/Duality.lean`.
* Envelopes need not be measurable: in integrals and `L^p` norms they are replaced by their local
  suprema `sup1`.
* In Theorem 7.1 the index set of the matrix `((A P) c, (I - P) c)` is `Λ ⊕ Γ` with positions in
  `E`; repeated positions are allowed, so no lift to `ℝ^(d+1)` is needed.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- `V^p ⊆ V^q` for `p ≤ q`. -/
theorem rangeSpace_mono {Γ : Set E} {F : Γ → E → ℂ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    rangeSpace F p ⊆ rangeSpace F q := by
  rintro f ⟨c, hc, hf⟩
  exact ⟨c, lpE_lt_top_of_le hp hpq hc, hf⟩

namespace IsLocFrame

variable {Γ : Set E} {Θ : E → ℝ≥0∞} {F G : Γ → E → ℂ} {K : E → E → ℂ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- The dual frame `G` is again a localized frame, with dual `F` and the same kernel. -/
theorem symm (h : IsLocFrame Γ Θ F G K) : IsLocFrame Γ Θ G F K :=
  ⟨h.relativelySeparated, h.amalgamNorm_lt_top, h.continuous_right, h.continuous_left,
    h.norm_right_le, h.norm_left_le, h.norm_kernel_le, h.kernel_eq', h.kernel_eq,
    h.reproduces_right, h.reproduces_left⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- Both frames of a localized frame are localized families. -/
theorem exists_isLocFamily (h : IsLocFrame Γ Θ F G K) :
    ∃ N : ℕ, IsLocFamily N ((↑) : Γ → E) Θ F ∧ IsLocFamily N ((↑) : Γ → E) Θ G := by
  obtain ⟨N, hN⟩ := isRelativelySeparated_iff.1 h.relativelySeparated
  exact ⟨N, ⟨hN, h.amalgamNorm_lt_top, h.norm_left_le⟩,
    ⟨hN, h.amalgamNorm_lt_top, h.norm_right_le⟩⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- The reproducing kernel is hermitian. -/
theorem kernel_conj (h : IsLocFrame Γ Θ F G K) (x z : E) : K z x = conj (K x z) := by
  rw [h.kernel_eq' z x, h.kernel_eq x z, Complex.conj_tsum]
  exact tsum_congr fun γ ↦ by
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

/-- The reproducing kernel is continuous in both variables. -/
theorem continuous_kernel (h : IsLocFrame Γ Θ F G K) : Continuous fun q : E × E ↦ K q.1 q.2 := by
  obtain ⟨N, hF, -⟩ := h.exists_isLocFamily
  obtain ⟨C, hC⟩ := exists_forall_le_of_amalgamNorm_lt_top h.amalgamNorm_lt_top
  have h1 : (fun q : E × E ↦ K q.1 q.2) = fun q ↦ ∑' γ, F γ q.1 * conj (G γ q.2) :=
    funext fun q ↦ h.kernel_eq _ _
  rw [h1, continuous_iff_continuousAt]
  intro q₀
  obtain ⟨m, hm, hle⟩ := hF.exists_majorant q₀.1
  have hopen : ball q₀.1 1 ×ˢ (univ : Set E) ∈ 𝓝 q₀ :=
    prod_mem_nhds (ball_mem_nhds _ one_pos) univ_mem
  refine (continuousOn_tsum (u := fun γ ↦ m γ * C) (s := ball q₀.1 1 ×ˢ (univ : Set E))
    (fun γ ↦ (((h.continuous_left γ).comp continuous_fst).mul (Complex.continuous_conj.comp
      ((h.continuous_right γ).comp continuous_snd))).continuousOn)
    (hm.mul_right _) fun γ q hq ↦ ?_).continuousAt hopen
  have hG : ‖G γ q.2‖ ≤ C := by
    have := ENNReal.toReal_mono ENNReal.coe_ne_top ((h.norm_right_le γ q.2).trans (hC _))
    rwa [toReal_eNorm] at this
  simp only [Pi.mul_apply, Function.comp_apply, norm_mul, RCLike.norm_conj]
  exact mul_le_mul (hle γ _ hq.1) hG (norm_nonneg _)
    ((norm_nonneg _).trans (hle γ _ hq.1))

/-- The kernel is integrable in the second variable. -/
theorem integrable_kernel (h : IsLocFrame Γ Θ F G K) (x : E) : Integrable fun z ↦ K x z := by
  refine ⟨(h.continuous_kernel.comp (Continuous.prodMk_right x)).aestronglyMeasurable, ?_⟩
  refine (lintegral_mono fun z ↦ (h.norm_kernel_le x z).trans (le_sup1 _ _)).trans_lt ?_
  rw [lintegral_sub_left_eq_self (sup1 Θ) x, ← amalgamNorm_eq]
  exact h.amalgamNorm_lt_top

/-- A series of reproduced localized functions with bounded coefficients is reproduced. -/
theorem tsum_eq_integral (h : IsLocFrame Γ Θ F G K) {J : Type*} {N : ℕ} {y : J → E}
    {Φ : E → ℝ≥0∞} {φ : J → E → ℂ} (hφ : IsLocFamily N y Φ φ) (hc : ∀ j, Continuous (φ j))
    (hr : ∀ j x, φ j x = ∫ z, K x z * φ j z) {c : J → ℂ} {M : ℝ≥0} (hcM : ∀ j, ‖c j‖ₑ ≤ M)
    (x : E) : ∑' j, c j * φ j x = ∫ z, K x z * ∑' j, c j * φ j z := by
  rw [hφ.integral_mul_tsum hc hcM (h.integrable_kernel x)]
  exact tsum_congr fun j ↦ by rw [← hr]

/-- `K` is the kernel of an idempotent operator. -/
theorem integral_kernel_mul_kernel (h : IsLocFrame Γ Θ F G K) (x y : E) :
    ∫ z, K x z * K z y = K x y := by
  obtain ⟨N, hF, -⟩ := h.exists_isLocFamily
  obtain ⟨C, hC⟩ := exists_forall_le_of_amalgamNorm_lt_top h.amalgamNorm_lt_top
  have h1 : ∀ z, K z y = ∑' γ, conj (G γ y) * F γ z := fun z ↦ by
    rw [h.kernel_eq]
    exact tsum_congr fun γ ↦ mul_comm _ _
  have h2 := h.tsum_eq_integral hF h.continuous_left h.reproduces_left
    (c := fun γ ↦ conj (G γ y)) (M := C) (fun γ ↦ by
      rw [RCLike.eNorm_conj]
      exact (h.norm_right_le γ y).trans (hC _)) x
  simp only [← h1] at h2
  exact h2.symm

/-- The coefficients of a function of `L^p` against the dual frame belong to `ℓ^p`. -/
theorem exists_coeff_le (h : IsLocFrame Γ Θ F G K) :
    ∃ C : ℝ≥0, ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : E → ℂ, AEStronglyMeasurable f volume →
      lpE p (fun γ : Γ ↦ ‖∫ x, f x * conj (G γ x)‖ₑ) ≤ C * eLpNorm f p volume := by
  obtain ⟨N, -, hG⟩ := h.exists_isLocFamily
  obtain ⟨C, hC⟩ := exists_schur_sup1 h.amalgamNorm_lt_top N
  refine ⟨C, fun p hp f hf ↦ ?_⟩
  have h1 := (hC _ hG.relSep p hp).2 (fun x ↦ ‖f x‖ₑ) hf.eNorm
  rw [eLpNorm_eNorm _ hf] at h1
  refine le_trans (lpE_mono fun γ ↦ ?_) h1
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
  rw [eNorm_mul, RCLike.eNorm_conj, mul_comm]
  exact mul_le_mul' (hG.le_sup1' γ x) le_rfl

/-- The expansion of a reproduced function of `L^p` in the frame. -/
theorem eq_tsum_coeff (h : IsLocFrame Γ Θ F G K) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℂ}
    (hfm : AEStronglyMeasurable f volume) (hfp : eLpNorm f p volume < ∞)
    (hr : ∀ x, f x = ∫ z, K x z * f z) :
    (lpE p fun γ : Γ ↦ ‖∫ x, f x * conj (G γ x)‖ₑ) < ∞ ∧
      ∀ x, f x = ∑' γ, (∫ z, f z * conj (G γ z)) * F γ x := by
  obtain ⟨N, hF, hG⟩ := h.exists_isLocFamily
  have := hF.relSep.countable
  obtain ⟨C, hC⟩ := h.exists_coeff_le
  obtain ⟨CS, hCS⟩ := exists_schur_sup1 h.amalgamNorm_lt_top N
  refine ⟨(hC p hp f hfm).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfp), fun x ↦ ?_⟩
  set T : ℝ≥0∞ := lpE p fun γ : Γ ↦ ∫⁻ z, sup1 Θ (z - γ) * ‖f z‖ₑ
  have hT : T < ∞ := by
    refine ((hCS _ hF.relSep p hp).2 (fun x ↦ ‖f x‖ₑ) hfm.eNorm).trans_lt ?_
    rw [eLpNorm_eNorm _ hfm]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hfp
  have hm : ∀ γ : Γ, AEStronglyMeasurable (fun z ↦ F γ x * (f z * conj (G γ z))) volume :=
    fun γ ↦ (hfm.mul
      (Complex.continuous_conj.comp (h.continuous_right γ)).aestronglyMeasurable).const_mul _
  have hfin : ∑' γ : Γ, ∫⁻ z, ‖F γ x * (f z * conj (G γ z))‖ₑ ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := (∑' γ : Γ, ‖F γ x‖ₑ) * T)
      (ENNReal.mul_ne_top ?_ hT.ne) ?_
    · have := hF.tsum_enorm_ne_top (c := fun _ ↦ 1) (M := 1) (fun _ ↦ by simp) x
      simpa using this
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun γ ↦ ?_
    have h4 : (∫⁻ z, ‖F γ x * (f z * conj (G γ z))‖ₑ) =
        ‖F γ x‖ₑ * ∫⁻ z, ‖f z * conj (G γ z)‖ₑ := by
      simp only [eNorm_mul (F γ x)]
      exact lintegral_const_mul' _ _ eNorm_ne_top
    rw [h4]
    refine mul_le_mul' le_rfl (le_trans (lintegral_mono fun z ↦ ?_)
      (le_lpE hp (fun γ : Γ ↦ ∫⁻ z, sup1 Θ (z - γ) * ‖f z‖ₑ) γ))
    rw [eNorm_mul, RCLike.eNorm_conj, mul_comm]
    exact mul_le_mul' (hG.le_sup1' γ z) le_rfl
  calc f x = ∫ z, K x z * f z := hr x
    _ = ∫ z, ∑' γ, F γ x * (f z * conj (G γ z)) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [h.kernel_eq, ← tsum_mul_right]
        exact tsum_congr fun γ ↦ by ring
    _ = ∑' γ, ∫ z, F γ x * (f z * conj (G γ z)) := integral_tsum hm hfin
    _ = ∑' γ, (∫ z, f z * conj (G γ z)) * F γ x :=
        tsum_congr fun γ ↦ by rw [integral_const_mul, mul_comm]

/-- `V^p` consists of the continuous functions of `L^p` that `K` reproduces. -/
theorem mem_rangeSpace_iff (h : IsLocFrame Γ Θ F G K) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℂ} :
    f ∈ rangeSpace F p ↔
      Continuous f ∧ eLpNorm f p volume < ∞ ∧ ∀ x, f x = ∫ z, K x z * f z := by
  obtain ⟨N, hF, -⟩ := h.exists_isLocFamily
  have := hF.relSep.countable
  constructor
  · rintro ⟨c, hc, hf⟩
    have hf' : f = fun x ↦ ∑' γ, c γ * F γ x := funext hf
    have hcM : ∀ γ, ‖c γ‖ₑ ≤ (lpNorm p c).toNNReal := fun γ ↦ by
      rw [ENNReal.coe_toNNReal hc.ne]
      exact le_lpE hp (fun γ ↦ ‖c γ‖ₑ) γ
    have hcont : Continuous fun x ↦ ∑' γ, c γ * F γ x :=
      hF.continuous_tsum h.continuous_left hcM
    rw [hf']
    refine ⟨hcont, ?_, h.tsum_eq_integral hF h.continuous_left h.reproduces_left hcM⟩
    obtain ⟨C, hC⟩ := exists_schur_sup1 h.amalgamNorm_lt_top N
    refine (eLpNorm_mono_eNorm (g := fun x ↦ ∑' γ : Γ, sup1 Θ (x - γ) * ‖c γ‖ₑ)
      hcont.aestronglyMeasurable fun x ↦ ?_).trans_lt ?_
    · rw [eNorm_eq_self]
      exact hF.enorm_tsum_le c x
    · exact ((hC _ hF.relSep p hp).1 _).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hc)
  · rintro ⟨hcont, hfp, hr⟩
    obtain ⟨h1, h2⟩ := h.eq_tsum_coeff hp hcont.aestronglyMeasurable hfp hr
    exact ⟨_, h1, h2⟩

/-- The sampling operator is bounded, formula (52). -/
theorem exists_lpNorm_restrict_le (h : IsLocFrame Γ Θ F G K) {Λ : Set E}
    (hΛ : IsRelativelySeparated Λ) :
    ∃ C : ℝ≥0, ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f ∈ rangeSpace F p,
      lpNorm p (fun a : Λ ↦ f a) ≤ C * eLpNorm f p volume := by
  obtain ⟨N, hF, -⟩ := h.exists_isLocFamily
  obtain ⟨N', hN'⟩ := isRelativelySeparated_iff.1 hΛ
  have hmono : ∀ {J : Type _} {y : J → E} {n : ℕ}, IsRelSep n y → n ≤ max N N' →
      IsRelSep (max N N') y := fun hy hn z ↦ (hy z).trans (by exact_mod_cast hn)
  obtain ⟨C₁, hC₁⟩ := h.exists_coeff_le
  obtain ⟨C₂, hC₂⟩ := exists_lpE_tsum_sub_le h.amalgamNorm_lt_top (max N N')
  refine ⟨C₂ * C₁, fun p hp f hf ↦ ?_⟩
  obtain ⟨hcont, hfp, hr⟩ := (h.mem_rangeSpace_iff hp).1 hf
  obtain ⟨-, hexp⟩ := h.eq_tsum_coeff hp hcont.aestronglyMeasurable hfp hr
  have h1 := hC₂ ((↑) : Λ → E) ((↑) : Γ → E) (hmono hN' (le_max_right _ _))
    (hmono hF.relSep (le_max_left _ _)) p hp fun γ : Γ ↦ ‖∫ x, f x * conj (G γ x)‖ₑ
  rw [lpNorm_eq_lpE, ENNReal.coe_mul, mul_assoc]
  refine le_trans (lpE_mono fun a ↦ ?_)
    (h1.trans (mul_le_mul' le_rfl (hC₁ p hp f hcont.aestronglyMeasurable)))
  rw [hexp a]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun γ ↦ ?_)
  rw [eNorm_mul, mul_comm]
  exact mul_le_mul' (h.norm_left_le γ a) le_rfl

/-- The reproducing formula for the kernel itself. -/
theorem reproduces_kernel (h : IsLocFrame Γ Θ F G K) (x y : E) : K x y = ∫ z, K x z * K z y :=
  (h.integral_kernel_mul_kernel x y).symm

/-- The coefficient of a synthesized function against the dual frame is given by the matrix of
the coefficients of the frame. -/
private theorem integral_synthesis_mul_conj (h : IsLocFrame Γ Θ F G K) {c : Γ → ℂ} {M : ℝ≥0}
    (hc : ∀ j, ‖c j‖ₑ ≤ M) (i : Γ) :
    ∫ x, (∑' j, c j * F j x) * conj (G i x) = ∑' j, (∫ x, F j x * conj (G i x)) * c j := by
  obtain ⟨N, hF, hG⟩ := h.exists_isLocFamily
  have := hF.relSep.countable
  have hint : Integrable fun x ↦ conj (G i x) :=
    hG.conj_family.integrable (fun j ↦ Complex.continuous_conj.comp (h.continuous_right j)) i
  have h1 := hF.integral_mul_tsum h.continuous_left hc hint
  simp only [mul_comm (conj (G i _))] at h1
  rw [h1]
  exact tsum_congr fun j ↦ mul_comm _ _

/-- The matrix `∫ F_j conj G_i` of the coefficients of the frame is idempotent. -/
private theorem tsum_coeff_mul_coeff (h : IsLocFrame Γ Θ F G K) (i j : Γ) :
    ∑' l, (∫ x, F l x * conj (G i x)) * (∫ x, F j x * conj (G l x)) =
      ∫ x, F j x * conj (G i x) := by
  obtain ⟨N, hF, -⟩ := h.exists_isLocFamily
  have hmem := hF.memLp h.continuous_left le_top j
  have htop : eLpNorm (F j) ∞ volume < ∞ := (memLp_iff_eLpNorm_of_ne_zero (by simp)).1 hmem
  obtain ⟨h1, h2⟩ := h.eq_tsum_coeff le_top (h.continuous_left j).aestronglyMeasurable htop
    (h.reproduces_left j)
  have hM : ∀ l : Γ, ‖∫ x, F j x * conj (G l x)‖ₑ ≤
      (lpE ∞ fun γ : Γ ↦ ‖∫ x, F j x * conj (G γ x)‖ₑ).toNNReal := fun l ↦ by
    rw [ENNReal.coe_toNNReal h1.ne]
    exact le_lpE le_top (fun γ : Γ ↦ ‖∫ x, F j x * conj (G γ x)‖ₑ) l
  rw [← h.integral_synthesis_mul_conj hM i]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only
    rw [h2 x])

/-- The coefficients of a function of `V^∞` are controlled by its values on a sampling set. -/
private theorem exists_envelope_coeff (h : IsLocFrame Γ Θ F G K) {Λ : Set E}
    (hΛ : IsRelativelySeparated Λ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hs : IsSamplingFor (rangeSpace F p) p Λ) :
    ∃ W : E → ℝ≥0∞, amalgamNorm W < ∞ ∧ ∀ f ∈ rangeSpace F ∞, ∀ γ : Γ,
      ‖∫ x, f x * conj (G γ x)‖ₑ ≤ ∑' l : Λ, W (l - γ) * ‖f l‖ₑ := by
  obtain ⟨N, hF, -⟩ := h.exists_isLocFamily
  obtain ⟨N', hN'⟩ := isRelativelySeparated_iff.1 hΛ
  have := hF.relSep.countable
  set N₀ := max N N'
  have hΓN : ∀ x : E, (Γ ∩ ball x 1).encard ≤ (N₀ : ℕ) := fun x ↦ by
    have h1 := (hF.relSep x).trans (show (N : ℕ∞) ≤ N₀ by exact_mod_cast le_max_left _ _)
    rwa [← Subtype.val_injective.encard_image, Subtype.image_preimage_coe] at h1
  have hΛN : ∀ x : E, (Λ ∩ ball x 1).encard ≤ (N₀ : ℕ) := fun x ↦ by
    have h1 := (hN' x).trans (show (N' : ℕ∞) ≤ N₀ by exact_mod_cast le_max_right _ _)
    rwa [← Subtype.val_injective.encard_image, Subtype.image_preimage_coe] at h1
  have hΘ := h.amalgamNorm_lt_top
  obtain ⟨W, hW, hcomp⟩ := exists_lintegral_mul_le (E := E) (amalgamNorm_neg_lt_top hΘ) hΘ
  set Θ₁ : E → ℝ≥0∞ := fun t ↦ Θ t + W t
  have hΘ₁ : amalgamNorm Θ₁ < ∞ :=
    (amalgamNorm_add_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hΘ, hW⟩)
  obtain ⟨C₁, hC₁⟩ := h.exists_coeff_le
  obtain ⟨Cs, hCs⟩ := hs
  obtain ⟨Ws, hWs, hpt⟩ := exists_envelope_range (E := E) hΘ₁ N₀ (C₁ * Cs)
  refine ⟨Ws, hWs, fun f hf ↦ ?_⟩
  set A : Λ → Γ → ℂ := fun l γ ↦ F γ l
  set P : Γ → Γ → ℂ := fun i j ↦ ∫ x, F j x * conj (G i x)
  have hAle : ∀ l γ, ‖A l γ‖ₑ ≤ Θ₁ (l - γ) := fun l γ ↦
    (h.norm_left_le γ l).trans le_self_add
  have hPle : ∀ i j, ‖P i j‖ₑ ≤ Θ₁ (i - j) := by
    intro i j
    refine le_trans ?_ le_add_self
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans ?_ (hcomp (i : E) (j : E)))
    refine lintegral_mono fun u ↦ ?_
    rw [eNorm_mul, RCLike.eNorm_conj, mul_comm]
    refine mul_le_mul' (le_trans ?_ (le_sup1 _ _)) ((h.norm_left_le j u).trans (le_sup1 _ _))
    simpa only [neg_sub] using h.norm_right_le i u
  have hmemF : ∀ (c : Γ → ℂ) (p : ℝ≥0∞), lpNorm p c < ∞ →
      (fun x ↦ ∑' j, c j * F j x) ∈ rangeSpace F p := fun c p hc ↦ ⟨c, hc, fun _ ↦ rfl⟩
  have hbdd : ∀ (c : Γ → ℂ) (p : ℝ≥0∞), 1 ≤ p → lpNorm p c < ∞ →
      ∀ j, ‖c j‖ₑ ≤ (lpNorm p c).toNNReal := fun c p hp hc j ↦ by
    rw [ENNReal.coe_toNNReal hc.ne]
    exact le_lpE hp (fun j ↦ ‖c j‖ₑ) j
  have hAPc : ∀ (c : Γ → ℂ) (p : ℝ≥0∞), 1 ≤ p → lpNorm p c < ∞ → ∀ l : Λ,
      ∑' i, A l i * ∑' j, P i j * c j = ∑' j, c j * F j l := by
    intro c p hp hc l
    obtain ⟨hcont, hfp, hr⟩ := (h.mem_rangeSpace_iff hp).1 (hmemF c p hc)
    obtain ⟨-, h2⟩ := h.eq_tsum_coeff hp hcont.aestronglyMeasurable hfp hr
    rw [h2 l]
    refine tsum_congr fun i ↦ ?_
    rw [h.integral_synthesis_mul_conj (hbdd c p hp hc) i, mul_comm]
  have hlow : ∀ c : Γ → ℂ, lpNorm p c < ∞ → lpNorm p (fun i ↦ ∑' j, P i j * c j) ≤
      (C₁ * Cs : ℝ≥0) * lpNorm p fun l ↦ ∑' i, A l i * ∑' j, P i j * c j := by
    intro c hc
    have hmem := hmemF c p hc
    obtain ⟨hcont, -, -⟩ := (h.mem_rangeSpace_iff hp).1 hmem
    have h1 := hC₁ p hp _ hcont.aestronglyMeasurable
    simp only [h.integral_synthesis_mul_conj (hbdd c p hp hc)] at h1
    have h2 : (fun l : Λ ↦ ∑' i, A l i * ∑' j, P i j * c j) =
        fun l : Λ ↦ ∑' j, c j * F j l := funext fun l ↦ hAPc c p hp hc l
    rw [h2, ENNReal.coe_mul, mul_assoc]
    exact h1.trans (mul_le_mul' le_rfl (hCs _ hmem).1)
  -- the estimate for `f`
  obtain ⟨hcont, hfp, hr⟩ := (h.mem_rangeSpace_iff le_top).1 hf
  obtain ⟨h1, h2⟩ := h.eq_tsum_coeff le_top hcont.aestronglyMeasurable hfp hr
  set c : Γ → ℂ := fun γ ↦ ∫ x, f x * conj (G γ x)
  have hc : lpNorm ∞ c < ∞ := h1
  have hPc : ∀ γ, ∑' j, P γ j * c j = c γ := fun γ ↦ by
    rw [← h.integral_synthesis_mul_conj (hbdd c ∞ le_top hc) γ]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [← h2 x])
  intro γ
  have hcle : ‖c γ‖ₑ ≤ ∑' l : Λ, Ws (l - γ) * ‖f l‖ₑ := by
    have h3 := hpt Λ Γ hΛN hΓN A P hAle hPle h.tsum_coeff_mul_coeff p hp hlow c hc γ
    rw [hPc] at h3
    refine h3.trans_eq (tsum_congr fun l ↦ ?_)
    rw [hAPc c ∞ le_top hc l, ← h2]
  exact hcle

/-- The key estimate for sampling sets: a pointwise inequality with an envelope. -/
theorem exists_envelope_of_isSamplingFor (h : IsLocFrame Γ Θ F G K) {Λ : Set E}
    (hΛ : IsRelativelySeparated Λ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hs : IsSamplingFor (rangeSpace F p) p Λ) :
    ∃ W : E → ℝ≥0∞, amalgamNorm W < ∞ ∧ ∀ f ∈ rangeSpace F ∞, ∀ x,
      ‖f x‖ₑ ≤ ∑' a : Λ, W (a - x) * ‖f a‖ₑ := by
  obtain ⟨N, hF, -⟩ := h.exists_isLocFamily
  have := hF.relSep.countable
  have hΘ := h.amalgamNorm_lt_top
  obtain ⟨Ws, hWs, hcle⟩ := h.exists_envelope_coeff hΛ hp hs
  obtain ⟨V, hV, hcompV⟩ := exists_tsum_mul_le (E := E) hΘ (amalgamNorm_neg_lt_top hWs) N
  refine ⟨fun t ↦ V (-t), amalgamNorm_neg_lt_top hV, fun f hf x ↦ ?_⟩
  obtain ⟨hcont, hfp, hr⟩ := (h.mem_rangeSpace_iff le_top).1 hf
  obtain ⟨-, h2⟩ := h.eq_tsum_coeff le_top hcont.aestronglyMeasurable hfp hr
  set c : Γ → ℂ := fun γ ↦ ∫ x, f x * conj (G γ x)
  calc ‖f x‖ₑ ≤ ∑' γ : Γ, Θ (x - γ) * ∑' l : Λ, Ws (l - γ) * ‖f l‖ₑ := by
        rw [h2 x]
        refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun γ ↦ ?_)
        rw [eNorm_mul, mul_comm]
        exact mul_le_mul' (h.norm_left_le γ x) (hcle f hf γ)
    _ = ∑' l : Λ, (∑' γ : Γ, Θ (x - γ) * Ws (l - γ)) * ‖f l‖ₑ := by
        simp only [← ENNReal.tsum_mul_left, ← mul_assoc]
        rw [tsum_comm]
        exact tsum_congr fun l ↦ ENNReal.tsum_mul_right
    _ ≤ ∑' l : Λ, V (-(l - x)) * ‖f l‖ₑ := by
        refine tsum_le_tsum fun l ↦ mul_le_mul' ?_ le_rfl
        rw [neg_sub]
        refine le_trans (le_of_eq (tsum_congr fun γ ↦ ?_)) (hcompV _ hF.relSep x (l : E))
        rw [neg_sub]

/-- The pointwise inequality implies sampling for all exponents. -/
theorem isSamplingFor_of_envelope (h : IsLocFrame Γ Θ F G K) {Λ : Set E}
    (hΛ : IsRelativelySeparated Λ) {W : E → ℝ≥0∞} (hW : amalgamNorm W < ∞)
    (hs : ∀ f ∈ rangeSpace F ∞, ∀ x, ‖f x‖ₑ ≤ ∑' a : Λ, W (a - x) * ‖f a‖ₑ) {q : ℝ≥0∞}
    (hq : 1 ≤ q) : IsSamplingFor (rangeSpace F q) q Λ := by
  obtain ⟨N, hN⟩ := isRelativelySeparated_iff.1 hΛ
  have := hN.countable
  have hW' := amalgamNorm_neg_lt_top hW
  obtain ⟨C₁, hC₁⟩ := exists_schur_sup1 hW' N
  obtain ⟨C₂, hC₂⟩ := h.exists_lpNorm_restrict_le hΛ
  refine ⟨max C₁ C₂, fun f hf ↦ ⟨?_, ?_⟩⟩
  · have hf' := rangeSpace_mono hq le_top hf
    obtain ⟨hcont, -, -⟩ := (h.mem_rangeSpace_iff hq).1 hf
    refine le_trans ?_ (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_left C₁ C₂)) le_rfl)
    rw [lpNorm_eq_lpE]
    refine le_trans ?_ ((hC₁ _ hN q hq).1 fun a : Λ ↦ ‖f a‖ₑ)
    refine eLpNorm_mono_eNorm hcont.aestronglyMeasurable fun x ↦ ?_
    rw [eNorm_eq_self]
    refine (hs f hf' x).trans (tsum_le_tsum fun a ↦ mul_le_mul' ?_ le_rfl)
    refine le_trans ?_ (le_sup1 _ _)
    rw [neg_sub]
  · exact (hC₂ q hq f hf).trans (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_right C₁ C₂)) le_rfl)

/-- Interpolation with control of the norm of the coefficients (open mapping theorem). -/
theorem exists_coeff_of_isInterpolatingFor (h : IsLocFrame Γ Θ F G K) {Λ : Set E}
    (hΛ : IsRelativelySeparated Λ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hs : IsInterpolatingFor (rangeSpace F p) p Λ) :
    ∃ C : ℝ≥0, ∀ a : Λ → ℂ, lpNorm p a < ∞ →
      ∃ b : Γ → ℂ, lpNorm p b ≤ C * lpNorm p a ∧ ∀ l : Λ, ∑' γ, b γ * F γ l = a l := by
  obtain ⟨N, hF, -⟩ := h.exists_isLocFamily
  obtain ⟨N', hN'⟩ := isRelativelySeparated_iff.1 hΛ
  have := hF.relSep.countable
  have := hN'.countable
  have hmono : ∀ {J : Type _} {y : J → E} {n : ℕ}, IsRelSep n y → n ≤ max N N' →
      IsRelSep (max N N') y := fun hy hn z ↦ (hy z).trans (by exact_mod_cast hn)
  obtain ⟨C₂, hC₂⟩ := exists_lpE_tsum_sub_le h.amalgamNorm_lt_top (max N N')
  let : MeasurableSpace Γ := ⊤
  let : MeasurableSpace Λ := ⊤
  have : Fact (1 ≤ p) := ⟨hp⟩
  let S : (Γ → ℂ) → Λ → ℂ := fun b l ↦ ∑' γ, b γ * F γ l
  have hbdd : ∀ b : Lp ℂ p (Measure.count : Measure Γ), ∀ γ, ‖b γ‖ₑ ≤ ‖b‖₊ := fun b γ ↦ by
    rw [← eNorm_eq_nnNorm, enorm_Lp_count]
    exact le_lpE hp (fun γ ↦ ‖b γ‖ₑ) γ
  have hS : ∀ b : Lp ℂ p (Measure.count : Measure Γ),
      (lpE p fun l ↦ ‖S b l‖ₑ) ≤ C₂ * ‖b‖ₑ := by
    intro b
    rw [enorm_Lp_count]
    refine le_trans (lpE_mono fun l ↦ ?_)
      (hC₂ ((↑) : Λ → E) ((↑) : Γ → E) (hmono hN' (le_max_right _ _))
        (hmono hF.relSep (le_max_left _ _)) p hp fun γ ↦ ‖b γ‖ₑ)
    refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun γ ↦ ?_)
    rw [eNorm_mul, mul_comm]
    exact mul_le_mul' (h.norm_left_le γ l) le_rfl
  have hmem : ∀ b : Lp ℂ p (Measure.count : Measure Γ), MemLp (S b) p Measure.count :=
    fun b ↦ memLp_count hp ((hS b).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_top)))
  have hsum : ∀ (b : Lp ℂ p (Measure.count : Measure Γ)) (l : Λ),
      Summable fun γ ↦ b γ * F γ l := fun b l ↦ hF.summable (hbdd b) l
  let T : Lp ℂ p (Measure.count : Measure Γ) →ₗ[ℂ] Lp ℂ p (Measure.count : Measure Λ) :=
    { toFun := fun b ↦ (hmem b).toLp (S b)
      map_add' := fun b b' ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun l ↦ ?_)
        have h1 := Measure.ae_count_iff.1 (Lp.coeFn_add b b')
        simp only [S, Pi.add_apply] at h1 ⊢
        rw [← (hsum b l).tsum_add (hsum b' l)]
        exact tsum_congr fun γ ↦ by rw [h1, add_mul]
      map_smul' := fun z b ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun l ↦ ?_)
        have h1 := Measure.ae_count_iff.1 (Lp.coeFn_smul z b)
        simp only [S, Pi.smul_apply, smul_eq_mul] at h1 ⊢
        rw [← tsum_mul_left]
        exact tsum_congr fun γ ↦ by rw [h1, mul_assoc] }
  have hTb : ∀ b, ∀ l, T b l = S b l := fun b ↦
    Measure.ae_count_iff.1 (hmem b).coeFn_toLp
  have hTle : ∀ b, ‖T b‖ ≤ C₂ * ‖b‖ := by
    intro b
    have h1 : ‖T b‖ₑ ≤ C₂ * ‖b‖ₑ := by
      rw [enorm_Lp_count]
      simp only [hTb]
      exact hS b
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm] at h1
    exact_mod_cast h1
  let Tc := T.mkContinuous C₂ hTle
  have hsurj : Function.Surjective Tc := by
    intro y
    have hy : lpNorm p (fun l ↦ y l) < ∞ := by
      rw [lpNorm_eq_lpE, ← enorm_Lp_count, ← ofReal_norm]
      exact ENNReal.ofReal_lt_top
    obtain ⟨f, ⟨c, hc, hf⟩, hfa⟩ := hs _ hy
    have hcm : MemLp c p Measure.count := memLp_count hp hc
    refine ⟨hcm.toLp c, Lp.ext (ae_of_all _ fun l ↦ ?_)⟩
    change T (hcm.toLp c) l = y l
    have h1 := Measure.ae_count_iff.1 hcm.coeFn_toLp
    rw [hTb, ← hfa l, hf]
    exact tsum_congr fun γ ↦ by rw [h1]
  obtain ⟨C, hC0, hC⟩ := Tc.exists_preimage_norm_le hsurj
  refine ⟨C.toNNReal, fun a ha ↦ ?_⟩
  have ham : MemLp a p Measure.count := memLp_count hp ha
  obtain ⟨b, hb, hbn⟩ := hC (ham.toLp a)
  have ha' := Measure.ae_count_iff.1 ham.coeFn_toLp
  refine ⟨fun γ ↦ b γ, ?_, fun l ↦ ?_⟩
  · have h1 : ‖b‖ₑ ≤ ENNReal.ofReal C * ‖ham.toLp a‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC0.le]
      exact ENNReal.ofReal_le_ofReal hbn
    rw [enorm_Lp_count, enorm_Lp_count] at h1
    simp only [ha'] at h1
    exact h1
  · have h1 : T b l = ham.toLp a l := by
      change Tc b l = _
      rw [hb]
    rw [hTb, ha'] at h1
    exact h1

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- The kernels at the points of a relatively separated family are a localized family. -/
private theorem isLocFamily_kernel (h : IsLocFrame Γ Θ F G K) {J : Type*} {N : ℕ} {y : J → E}
    (hy : IsRelSep N y) : IsLocFamily N y Θ fun j z ↦ K z (y j) :=
  ⟨hy, h.amalgamNorm_lt_top, fun j z ↦ h.norm_kernel_le z (y j)⟩

/-- The kernel is continuous in the first variable. -/
private theorem continuous_kernel_left (h : IsLocFrame Γ Θ F G K) (y : E) :
    Continuous fun z ↦ K z y :=
  h.continuous_kernel.comp (Continuous.prodMk_left y)

/-- For an interpolating set the adjoint of the sampling matrix is bounded below in `ℓ^q`, where
`q` is the dual exponent. -/
private theorem exists_lpNorm_le_adjoint (h : IsLocFrame Γ Θ F G K) {Λ : Set E}
    (hΛ : IsRelativelySeparated Λ) {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hp : 1 ≤ p)
    (hq : 1 ≤ q) (hs : IsInterpolatingFor (rangeSpace F p) p Λ) :
    ∃ C : ℝ≥0, ∀ c : Λ → ℂ, (Function.support c).Finite →
      lpNorm q c ≤ C * lpNorm q fun γ : Γ ↦ ∑' l : Λ, conj (F γ l) * c l := by
  obtain ⟨N, hF, -⟩ := h.exists_isLocFamily
  have := hF.relSep.countable
  obtain ⟨Ci, hCi⟩ := h.exists_coeff_of_isInterpolatingFor hΛ hp hs
  refine ⟨Ci, fun c hc ↦ ?_⟩
  set t := hc.toFinset
  have ht : ∀ l ∉ t, c l = 0 := fun l hl ↦ by simpa [t] using hl
  obtain ⟨a, -, ha1, hac⟩ := exists_lpNorm_le_enorm_sum (p := p) (q := q) c t ht
  obtain ⟨b, hb, hbF⟩ := hCi a (ha1.trans_lt ENNReal.one_lt_top)
  have hb1 : lpNorm p b ≤ Ci :=
    hb.trans ((mul_le_mul' le_rfl ha1).trans_eq (mul_one _))
  have hbM : ∀ γ, ‖b γ‖ₑ ≤ Ci := fun γ ↦ (le_lpE hp (fun γ ↦ ‖b γ‖ₑ) γ).trans hb1
  set d : Γ → ℂ := fun γ ↦ ∑' l : Λ, conj (F γ l) * c l with hd
  have hdt : ∀ γ, conj (d γ) = ∑ l ∈ t, conj (c l) * F γ l := fun γ ↦ by
    simp only [hd]
    rw [tsum_eq_sum (s := t) fun l hl ↦ by rw [ht l hl, mul_zero], map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  have hsum : ∑ l ∈ t, conj (c l) * a l = ∑' γ, b γ * conj (d γ) := by
    have h1 : ∀ γ, b γ * conj (d γ) = ∑ l ∈ t, conj (c l) * (b γ * F γ l) := fun γ ↦ by
      rw [hdt, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ mul_left_comm _ _ _
    simp only [h1]
    rw [Summable.tsum_finsetSum fun (i : Λ) _ ↦ (hF.summable hbM (i : E)).mul_left (conj (c i))]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [tsum_mul_left, hbF]
  refine hac.trans ?_
  rw [hsum]
  refine (enorm_tsum_mul_le_lpE (p := p) (q := q) hp hq b fun γ ↦ conj (d γ)).trans ?_
  simp only [RCLike.eNorm_conj]
  exact mul_le_mul' hb1 le_rfl

/-- The kernels at the points of an interpolating set, seen in `L²`, satisfy the lower bound of a
Riesz sequence. -/
private theorem exists_riesz_kernel (h : IsLocFrame Γ Θ F G K) {Λ : Set E}
    (hΛ : IsRelativelySeparated Λ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hs : IsInterpolatingFor (rangeSpace F p) p Λ) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : Λ → Lp ℂ 2 (volume : Measure E), (∀ l, k l =ᵐ[volume] fun z ↦ K z l) →
      ∀ c : Λ →₀ ℂ, r * ∑ j ∈ c.support, ‖c j‖ ^ 2 ≤ ‖∑ j ∈ c.support, c j • k j‖ ^ 2 := by
  classical
  obtain ⟨N, hF, -⟩ := h.exists_isLocFamily
  obtain ⟨N', hN'⟩ := isRelativelySeparated_iff.1 hΛ
  have := hF.relSep.countable
  have := hN'.countable
  set N₀ := max N N'
  have hΓ₀ : IsRelSep N₀ ((↑) : Γ → E) := fun z ↦
    (hF.relSep z).trans (by exact_mod_cast le_max_left N N')
  have hΛ₀ : IsRelSep N₀ ((↑) : Λ → E) := fun z ↦
    (hN' z).trans (by exact_mod_cast le_max_right N N')
  have hΘ := h.amalgamNorm_lt_top
  set q : ℝ≥0∞ := (1 - p⁻¹)⁻¹ with hqdef
  have : ENNReal.HolderConjugate p q := by
    rw [ENNReal.holderConjugate_iff, hqdef, inv_inv]
    exact add_tsub_cancel_of_le (ENNReal.inv_le_one.2 hp)
  have hq : 1 ≤ q := ENNReal.one_le_inv.2 tsub_le_self
  obtain ⟨Ci, hlow⟩ := h.exists_lpNorm_le_adjoint (q := q) hΛ hp hq hs
  obtain ⟨Wa, hWa, hpt⟩ := exists_envelope_of_boundedBelow (E := E)
    (amalgamNorm_neg_lt_top hΘ) N₀ Ci
  obtain ⟨Cs, hCs⟩ := exists_lpE_tsum_sub_le (amalgamNorm_neg_lt_top hWa) N₀
  obtain ⟨Cb, hCb⟩ := h.symm.exists_coeff_le
  have h2 : (1 : ℝ≥0∞) ≤ 2 := one_le_two
  set Cr : ℝ≥0 := Cs * Cb
  have ha : (0 : ℝ) < 1 / ((Cr : ℝ) + 1) ^ 2 := by positivity
  refine ⟨_, ha, fun k hk c ↦ ?_⟩
  have hKfam := h.isLocFamily_kernel hN'
  have hKm : ∀ l : Λ, MemLp (fun z ↦ K z l) 2 volume := fun l ↦
    hKfam.memLp (fun l ↦ h.continuous_kernel_left l) h2 l
  set S : Lp ℂ 2 (volume : Measure E) := ∑ j ∈ c.support, c j • k j with hSdef
  have hSae : (S : E → ℂ) =ᵐ[volume] fun z ↦ ∑ j ∈ c.support, c j * K z j := by
    have h1 : ∀ᵐ z, ∀ j ∈ c.support,
        ((c j • k j : Lp ℂ 2 (volume : Measure E)) : E → ℂ) z = c j * K z j := by
      rw [eventually_all_finset]
      intro j _
      filter_upwards [Lp.coeFn_smul (c j) (k j), hk j] with z h1 h3
      rw [h1, Pi.smul_apply, smul_eq_mul, h3]
    filter_upwards [Lp.coeFn_finsetSum c.support fun j ↦ c j • k j, h1] with z h3 h4
    rw [hSdef, h3, Finset.sum_apply]
    exact Finset.sum_congr rfl h4
  set d : Γ → ℂ := fun γ ↦ ∑' l : Λ, conj (F γ l) * c l with hd
  have hdS : ∀ γ : Γ, ∫ z, S z * conj (F γ z) = d γ := by
    intro γ
    have hint : ∀ j : Λ, Integrable fun z ↦ K z j * conj (F γ z) := fun j ↦
      (hKm j).integrable_mul (hF.conj_family.memLp
        (fun γ ↦ Complex.continuous_conj.comp (h.continuous_left γ)) h2 γ)
    have h1 : ∀ j : Λ, ∫ z, K z j * conj (F γ z) = conj (F γ j) := fun j ↦ by
      rw [h.reproduces_left γ j, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [map_mul, ← h.kernel_conj (j : E) z]
    calc ∫ z, S z * conj (F γ z)
        = ∫ z, ∑ j ∈ c.support, c j * (K z j * conj (F γ z)) := by
          refine integral_congr_ae ?_
          filter_upwards [hSae] with z hz
          rw [hz, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
      _ = ∑ j ∈ c.support, c j * conj (F γ j) := by
          rw [integral_finsetSum _ fun j _ ↦ (hint j).const_mul _]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, h1]
      _ = d γ := by
          simp only [hd]
          rw [tsum_eq_sum (s := c.support) fun l hl ↦ by
            rw [Finsupp.notMem_support_iff.1 hl, mul_zero]]
          exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hBessel : (lpE 2 fun γ ↦ ‖d γ‖ₑ) ≤ Cb * ‖S‖ₑ := by
    have h1 := hCb 2 h2 (fun z ↦ S z) (Lp.aestronglyMeasurable S)
    simp only [hdS] at h1
    rwa [Lp.eNorm_def]
  have hfin : (Function.support c).Finite := c.hasFiniteSupport
  have hcb : lpNorm ∞ c < ∞ := by
    rw [lpNorm_eq_lpE]
    exact lpE_lt_top_of_finite_support le_top
      (hfin.subset fun j hj ↦ by simpa using hj) fun j ↦ eNorm_ne_top
  have hpoint := hpt ((↑) : Γ → E) ((↑) : Λ → E) hΓ₀ hΛ₀ (fun γ l ↦ conj (F γ l))
    (fun γ l ↦ by
      rw [RCLike.eNorm_conj, neg_sub]
      exact h.norm_left_le γ l) q hq hlow c hcb
  have hc2 : (lpE 2 fun l ↦ ‖c l‖ₑ) ≤ Cr * ‖S‖ₑ := by
    have h1 := hCs ((↑) : Λ → E) ((↑) : Γ → E) hΛ₀ hΓ₀ 2 h2 fun γ ↦ ‖d γ‖ₑ
    rw [ENNReal.coe_mul, mul_assoc]
    refine le_trans (lpE_mono fun l ↦ ?_) (h1.trans (mul_le_mul' le_rfl hBessel))
    refine (hpoint l).trans_eq (tsum_congr fun γ ↦ ?_)
    rw [neg_sub]
  have h3 : (lpE 2 fun l ↦ ‖c l‖ₑ) ^ (2 : ℝ) = ∑ j ∈ c.support, ‖c j‖ₑ ^ (2 : ℝ) := by
    rw [lpE, ite_eq_right (ENNReal.ofNat_ne_top (n := 2))]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
    exact tsum_eq_sum fun l hl ↦ by
      rw [Finsupp.notMem_support_iff.1 hl, eNorm_zero, ENNReal.zero_rpow_of_pos two_pos]
  have h4 : ∑ j ∈ c.support, ‖c j‖ₑ ^ 2 ≤ (Cr * ‖S‖ₑ) ^ 2 := by
    have := pow_le_pow_left hc2 2
    simpa only [← ENNReal.rpow_two, h3] using this
  have h5 : ∑ j ∈ c.support, ‖c j‖ ^ 2 ≤ ((Cr : ℝ) * ‖S‖) ^ 2 := by
    simp only [eNorm_eq_nnNorm] at h4
    have h7 : ∑ j ∈ c.support, ‖c j‖₊ ^ 2 ≤ (Cr * ‖S‖₊) ^ 2 := by exact_mod_cast h4
    have h8 := NNReal.coe_le_coe.2 h7
    simpa only [NNReal.coe_sum, NNReal.coe_pow, NNReal.coe_mul, coe_nnNorm] using h8
  have h6 : ((Cr : ℝ) * ‖S‖) ^ 2 ≤ (((Cr : ℝ) + 1) * ‖S‖) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg Cr.coe_nonneg (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)) 2
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm, ← mul_pow]
  exact h5.trans h6

/-- The key property of interpolating sets: the Gram matrix `K(a, b)` has a localized inverse. -/
theorem exists_gram_inverse_of_isInterpolatingFor (h : IsLocFrame Γ Θ F G K) {Λ : Set E}
    (hΛ : IsRelativelySeparated Λ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hs : IsInterpolatingFor (rangeSpace F p) p Λ) :
    ∃ (W : E → ℝ≥0∞) (B : Λ → Λ → ℂ), amalgamNorm W < ∞ ∧ (∀ a b, ‖B a b‖ₑ ≤ W (a - b)) ∧
      open scoped Classical in
        (∀ a b : Λ, ∑' x : Λ, B a x * K x b = if a = b then 1 else 0) ∧
          ∀ a b : Λ, ∑' x : Λ, K a x * B x b = if a = b then 1 else 0 := by
  classical
  obtain ⟨N, hN⟩ := isRelativelySeparated_iff.1 hΛ
  have := hN.countable
  have hΘ := h.amalgamNorm_lt_top
  have hKm : ∀ l : Λ, MemLp (fun z ↦ K z l) 2 volume := fun l ↦
    (h.isLocFamily_kernel hN).memLp (fun l ↦ h.continuous_kernel_left l) one_le_two l
  set k : Λ → Lp ℂ 2 (volume : Measure E) := fun l ↦ (hKm l).toLp _ with hk
  have hinner : ∀ i j : Λ, inner ℂ (k i) (k j) = K i j := by
    intro i j
    rw [MeasureTheory.L2.inner_def, h.reproduces_kernel i j]
    refine integral_congr_ae ?_
    filter_upwards [(hKm i).coeFn_toLp, (hKm j).coeFn_toLp] with z h1 h3
    rw [RCLike.inner_apply, hk]
    dsimp only
    rw [h1, h3, ← h.kernel_conj z i, mul_comm]
  have hgram : ∀ i j : Λ, ‖inner ℂ (k i) (k j)‖ₑ ≤ Θ ((i : E) - j) := fun i j ↦ by
    rw [hinner]
    exact h.norm_kernel_le _ _
  obtain ⟨r, ha, hriesz⟩ := h.exists_riesz_kernel hΛ hp hs
  obtain ⟨W, hW, hinv⟩ := exists_localized_inverse (E := E) hΘ N ha
  obtain ⟨B, hBle, hBsym, hB⟩ := hinv ((↑) : Λ → E) hN k hgram
    (hriesz k fun l ↦ (hKm l).coeFn_toLp)
  have hKB : ∀ a b : Λ, ∑' x : Λ, K a x * B x b = if a = b then 1 else 0 := fun a b ↦ by
    have h1 : ∑' x : Λ, K a x * B x b = ∑' x : Λ, inner ℂ (k a) (k x) * B x b :=
      tsum_congr fun x ↦ by rw [hinner]
    rw [h1]
    convert hB a b
  refine ⟨W, B, hW, hBle, fun a b ↦ ?_, hKB⟩
  have h1 := congrArg conj (hKB b a)
  rw [Complex.conj_tsum, apply_ite conj, map_one, map_zero] at h1
  simp only [eq_comm (a := a)]
  rw [← h1]
  exact tsum_congr fun x ↦ by
    rw [map_mul, ← h.kernel_conj (b : E) x, ← hBsym, mul_comm]

/-- Interpolating sets have localized Lagrange functions. -/
theorem exists_lagrange_of_isInterpolatingFor (h : IsLocFrame Γ Θ F G K) {Λ : Set E}
    (hΛ : IsRelativelySeparated Λ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hs : IsInterpolatingFor (rangeSpace F p) p Λ) :
    ∃ (W : E → ℝ≥0∞) (l : Λ → E → ℂ), amalgamNorm W < ∞ ∧ (∀ a, l a ∈ rangeSpace F 1) ∧
      (∀ a x, ‖l a x‖ₑ ≤ W (x - a)) ∧
      open scoped Classical in ∀ a b : Λ, l a b = if a = b then 1 else 0 := by
  classical
  obtain ⟨N, hN⟩ := isRelativelySeparated_iff.1 hΛ
  have := hN.countable
  have hΘ := h.amalgamNorm_lt_top
  obtain ⟨W, B, hW, hBle, -, hKB⟩ := h.exists_gram_inverse_of_isInterpolatingFor hΛ hp hs
  obtain ⟨C, hC⟩ := exists_forall_le_of_amalgamNorm_lt_top hW
  obtain ⟨V, hV, hcomp⟩ := exists_tsum_mul_le (E := E) hΘ hW N
  have hKfam := h.isLocFamily_kernel hN
  have hKc : ∀ b : Λ, Continuous fun z ↦ K z b := fun b ↦ h.continuous_kernel_left b
  have hBM : ∀ a b : Λ, ‖B b a‖ₑ ≤ C := fun a b ↦ (hBle b a).trans (hC _)
  set l : Λ → E → ℂ := fun a x ↦ ∑' b : Λ, B b a * K x b
  have hle : ∀ a x, ‖l a x‖ₑ ≤ V (x - a) := fun a x ↦ by
    refine eNorm_tsum_le_tsum_eNorm.trans
      (le_trans (tsum_le_tsum fun b ↦ ?_) (hcomp _ hN x (a : E)))
    rw [eNorm_mul, mul_comm]
    exact mul_le_mul' (h.norm_kernel_le x b) (hBle b a)
  refine ⟨V, l, hV, fun a ↦ ?_, hle, fun a b ↦ ?_⟩
  · have hcont : Continuous (l a) := hKfam.continuous_tsum hKc (hBM a)
    refine (h.mem_rangeSpace_iff le_rfl).2 ⟨hcont, ?_,
      h.tsum_eq_integral hKfam hKc (fun b x ↦ h.reproduces_kernel x b) (hBM a)⟩
    rw [eLpNorm_one_eq_lintegral_eNorm hcont.aestronglyMeasurable]
    refine (lintegral_mono fun x ↦ (hle a x).trans (le_sup1 _ _)).trans_lt ?_
    rw [lintegral_sub_right_eq_self (sup1 V) (a : E), ← amalgamNorm_eq]
    exact hV
  · have h1 : l a b = ∑' x : Λ, K b x * B x a := tsum_congr fun x ↦ mul_comm _ _
    rw [h1, hKB]
    simp only [eq_comm]

/-- Localized Lagrange functions solve the interpolation problem for all exponents. -/
theorem isInterpolatingFor_of_lagrange (h : IsLocFrame Γ Θ F G K) {Λ : Set E}
    (hΛ : IsRelativelySeparated Λ) {W : E → ℝ≥0∞} (hW : amalgamNorm W < ∞) {l : Λ → E → ℂ}
    (hl : ∀ a, l a ∈ rangeSpace F ∞) (hlW : ∀ a x, ‖l a x‖ₑ ≤ W (x - a))
    (hl1 : open scoped Classical in ∀ a b : Λ, l a b = if a = b then 1 else 0) {q : ℝ≥0∞}
    (hq : 1 ≤ q) : IsInterpolatingFor (rangeSpace F q) q Λ := by
  classical
  obtain ⟨N, hN⟩ := isRelativelySeparated_iff.1 hΛ
  have := hN.countable
  have hlfam : IsLocFamily N ((↑) : Λ → E) W l := ⟨hN, hW, hlW⟩
  have hlc : ∀ a, Continuous (l a) := fun a ↦ ((h.mem_rangeSpace_iff le_top).1 (hl a)).1
  have hlr : ∀ a x, l a x = ∫ z, K x z * l a z := fun a ↦
    ((h.mem_rangeSpace_iff le_top).1 (hl a)).2.2
  intro a ha
  have haM : ∀ i, ‖a i‖ₑ ≤ (lpNorm q a).toNNReal := fun i ↦ by
    rw [ENNReal.coe_toNNReal ha.ne]
    exact le_lpE hq (fun i ↦ ‖a i‖ₑ) i
  have hcont : Continuous fun x ↦ ∑' i, a i * l i x := hlfam.continuous_tsum hlc haM
  refine ⟨fun x ↦ ∑' i, a i * l i x, (h.mem_rangeSpace_iff hq).2
    ⟨hcont, ?_, h.tsum_eq_integral hlfam hlc hlr haM⟩, fun b ↦ ?_⟩
  · obtain ⟨C, hC⟩ := exists_schur_sup1 hW N
    refine (eLpNorm_mono_eNorm (g := fun x ↦ ∑' i : Λ, sup1 W (x - i) * ‖a i‖ₑ)
      hcont.aestronglyMeasurable fun x ↦ ?_).trans_lt ?_
    · rw [eNorm_eq_self]
      exact hlfam.enorm_tsum_le a x
    · exact ((hC _ hN q hq).1 _).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ha)
  · dsimp only
    rw [tsum_eq_single b fun i hi ↦ by rw [hl1, ite_eq_right hi, mul_zero], hl1,
      ite_eq_left rfl, mul_one]

/-- A bounded sequence of `V^∞` has a subsequence that converges locally uniformly to a function of
`V^∞`. -/
theorem exists_subseq_tendstoLocallyUniformly (h : IsLocFrame Γ Θ F G K) {f : ℕ → E → ℂ}
    (hf : ∀ j, f j ∈ rangeSpace F ∞) {C : ℝ} (hC : ∀ j x, ‖f j x‖ ≤ C) :
    ∃ (k : ℕ → ℕ) (g : E → ℂ), StrictMono k ∧ g ∈ rangeSpace F ∞ ∧ (∀ x, ‖g x‖ ≤ C) ∧
      TendstoLocallyUniformly (fun j ↦ f (k j)) g atTop := by
  obtain ⟨N, hF, -⟩ := h.exists_isLocFamily
  have := hF.relSep.countable
  obtain ⟨C₁, hC₁⟩ := h.exists_coeff_le
  set d : ℕ → Γ → ℂ := fun j γ ↦ ∫ x, f j x * conj (G γ x)
  set M : ℝ≥0 := C₁ * C.toNNReal
  have hmem := fun j ↦ (h.mem_rangeSpace_iff le_top).1 (hf j)
  have hdM : ∀ j γ, ‖d j γ‖ ≤ M := by
    intro j γ
    have h1 : ‖d j γ‖ₑ ≤ M := by
      refine (le_lpE le_top (fun γ ↦ ‖d j γ‖ₑ) γ).trans
        ((hC₁ ∞ le_top (f j) (hmem j).1.aestronglyMeasurable).trans ?_)
      rw [ENNReal.coe_mul]
      refine mul_le_mul' le_rfl ?_
      rw [eLpNorm_exponent_top (hmem j).1.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ ?_)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC j x)
    rw [eNorm_eq_nnNorm] at h1
    exact_mod_cast h1
  have hcpt : IsCompact (Set.pi univ fun _ : Γ ↦ closedBall (0 : ℂ) M) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  obtain ⟨d₀, hd₀, k, hk, hlim⟩ := hcpt.tendsto_subseq (x := d) fun j γ _ ↦
    mem_closedBall_zero_iff.2 (hdM j γ)
  have hd₀M : ∀ γ, ‖d₀ γ‖ ≤ M := fun γ ↦ mem_closedBall_zero_iff.1 (hd₀ γ (mem_univ _))
  have hd₀e : ∀ γ, ‖d₀ γ‖ₑ ≤ M := fun γ ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hd₀M γ)
  set g : E → ℂ := fun x ↦ ∑' γ, d₀ γ * F γ x
  have hg : g ∈ rangeSpace F ∞ := by
    refine ⟨d₀, ?_, fun _ ↦ rfl⟩
    rw [lpNorm_eq_lpE, lpE, ite_eq_left rfl]
    exact (iSup_le hd₀e).trans_lt ENNReal.coe_lt_top
  have hconv : TendstoLocallyUniformly (fun j ↦ f (k j)) g atTop := by
    have h1 := hF.tendstoLocallyUniformly_tsum (M := M)
      (d := fun j ↦ d (k j)) (d₀ := d₀) (fun j γ ↦ hdM _ γ) hd₀M
      (fun γ ↦ (tendsto_pi_nhds.1 hlim γ))
    have h2 : (fun j ↦ f (k j)) = fun j x ↦ ∑' γ, d (k j) γ * F γ x := by
      funext j x
      exact (h.eq_tsum_coeff le_top (hmem (k j)).1.aestronglyMeasurable (hmem (k j)).2.1
        (hmem (k j)).2.2).2 x
    rw [h2]
    exact h1
  refine ⟨k, g, hk, hg, fun x ↦ ?_, hconv⟩
  exact le_of_tendsto (hconv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)).norm
    (Eventually.of_forall fun j ↦ hC _ x)

/-- The pairing of a function of `V^∞` with a synthesized function of `V^1` is computed on the
coefficients. -/
private theorem integral_mul_conj_synthesis (h : IsLocFrame Γ Θ F G K) {f : E → ℂ}
    (hf : f ∈ rangeSpace F ∞) {b : Γ → ℂ} (hb : ∑' γ, ‖b γ‖ₑ ≠ ∞) :
    ∫ x, f x * conj (∑' γ, b γ * F γ x) =
      ∑' γ, conj (b γ) * ∫ x, f x * conj (F γ x) := by
  obtain ⟨N, hF, -⟩ := h.exists_isLocFamily
  have := hF.relSep.countable
  have hcont := ((h.mem_rangeSpace_iff le_top).1 hf).1
  have hm : ∀ γ : Γ, AEStronglyMeasurable
      (fun x ↦ conj (b γ) * (f x * conj (F γ x))) volume := fun γ ↦
    (hcont.aestronglyMeasurable.mul (Complex.continuous_conj.comp
      (h.continuous_left γ)).aestronglyMeasurable).const_mul _
  have hfin : ∑' γ : Γ, ∫⁻ x, ‖conj (b γ) * (f x * conj (F γ x))‖ₑ ≠ ∞ := by
    obtain ⟨c, hc, hfc⟩ := hf
    obtain ⟨CS, hCS⟩ := exists_sup1_bounds h.amalgamNorm_lt_top N
    have hfb : ∀ x, ‖f x‖ₑ ≤ lpNorm ∞ c * CS := fun x ↦ by
      rw [hfc]
      refine (hF.enorm_tsum_le c x).trans ?_
      refine (tsum_le_tsum fun γ ↦ mul_le_mul' le_rfl
        (le_lpE le_top (fun γ ↦ ‖c γ‖ₑ) γ)).trans ?_
      rw [ENNReal.tsum_mul_right, mul_comm]
      exact mul_le_mul' le_rfl ((hCS _ hF.relSep).1 x)
    refine ne_top_of_le_ne_top (b := (∑' γ, ‖b γ‖ₑ) * (lpNorm ∞ c * CS * amalgamNorm Θ))
      (ENNReal.mul_ne_top ?_ (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top hc.ne ENNReal.coe_ne_top) h.amalgamNorm_lt_top.ne)) ?_
    · exact hb
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun γ ↦ ?_
    have h4 : (∫⁻ x, ‖conj (b γ) * (f x * conj (F γ x))‖ₑ) =
        ‖b γ‖ₑ * ∫⁻ x, ‖f x * conj (F γ x)‖ₑ := by
      simp only [eNorm_mul (conj (b γ)), RCLike.eNorm_conj (b γ)]
      exact lintegral_const_mul' _ _ eNorm_ne_top
    rw [h4]
    refine mul_le_mul' le_rfl ?_
    refine (lintegral_mono (g := fun x ↦ lpNorm ∞ c * CS * sup1 Θ (x - γ)) fun x ↦ ?_).trans ?_
    · rw [eNorm_mul, RCLike.eNorm_conj]
      exact mul_le_mul' (hfb x) (hF.le_sup1' γ x)
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hc.ne ENNReal.coe_ne_top),
      lintegral_sub_right_eq_self (sup1 Θ) (γ : E), ← amalgamNorm_eq]
  calc ∫ x, f x * conj (∑' γ, b γ * F γ x)
      = ∫ x, ∑' γ, conj (b γ) * (f x * conj (F γ x)) := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [Complex.conj_tsum, ← tsum_mul_left]
        exact tsum_congr fun γ ↦ by
          rw [map_mul]
          ring
    _ = ∑' γ, ∫ x, conj (b γ) * (f x * conj (F γ x)) := integral_tsum hm hfin
    _ = ∑' γ, conj (b γ) * ∫ x, f x * conj (F γ x) := tsum_congr fun γ ↦ integral_const_mul _ _

/-- Uniform boundedness: if the pairings of a sequence of `V^∞` with every function of `V^1` are
bounded, the coefficients of the sequence are uniformly bounded. -/
private theorem exists_coeff_bound_of_weak (h : IsLocFrame Γ Θ F G K) {f : ℕ → E → ℂ}
    (hf : ∀ j, f j ∈ rangeSpace F ∞)
    (hw : ∀ g ∈ rangeSpace F 1, ∃ B : ℝ, ∀ j, ‖∫ x, f j x * conj (g x)‖ ≤ B) :
    ∃ C : ℝ≥0, ∀ j γ, ‖∫ x, f j x * conj (F γ x)‖ ≤ C := by
  classical
  obtain ⟨N, hF, -⟩ := h.exists_isLocFamily
  have := hF.relSep.countable
  let : MeasurableSpace Γ := ⊤
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  obtain ⟨C₁, hC₁⟩ := h.symm.exists_coeff_le
  have hmem := fun j ↦ (h.mem_rangeSpace_iff le_top).1 (hf j)
  set d : (E → ℂ) → Γ → ℂ := fun u γ ↦ ∫ x, u x * conj (F γ x)
  have hdfin : ∀ u : E → ℂ, Continuous u → eLpNorm u ∞ volume < ∞ →
      ∃ D : ℝ≥0, ∀ γ, ‖d u γ‖ₑ ≤ D := by
    intro u hu hfin
    have h1 : (lpE ∞ fun γ ↦ ‖d u γ‖ₑ) < ∞ :=
      (hC₁ ∞ le_top u hu.aestronglyMeasurable).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin)
    refine ⟨(lpE ∞ fun γ ↦ ‖d u γ‖ₑ).toNNReal, fun γ ↦ ?_⟩
    rw [ENNReal.coe_toNNReal h1.ne]
    exact le_lpE le_top (fun γ ↦ ‖d u γ‖ₑ) γ
  choose D hD using fun j ↦ hdfin (f j) (hmem j).1 (hmem j).2.1
  have hbnorm : ∀ b : Lp ℂ 1 (Measure.count : Measure Γ), ∑' γ, ‖b γ‖ₑ = ‖b‖ₑ := fun b ↦ by
    rw [enorm_Lp_count]
    simp [lpE]
  have hbsum : ∀ (b : Lp ℂ 1 (Measure.count : Measure Γ)) (j : ℕ),
      ∑' γ, ‖b γ * conj (d (f j) γ)‖ₑ ≤ D j * ‖b‖ₑ := fun b j ↦ by
    rw [← hbnorm, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun γ ↦ ?_
    rw [eNorm_mul, RCLike.eNorm_conj, mul_comm]
    exact mul_le_mul' (hD j γ) le_rfl
  have hs : ∀ (b : Lp ℂ 1 (Measure.count : Measure Γ)) (j : ℕ),
      Summable fun γ ↦ b γ * conj (d (f j) γ) := fun b j ↦
    Summable.of_eNorm (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (by rw [← ofReal_norm]; exact ENNReal.ofReal_ne_top)) (hbsum b j))
  let ψ₀ : ℕ → Lp ℂ 1 (Measure.count : Measure Γ) →ₗ[ℂ] ℂ := fun j ↦
    { toFun := fun b ↦ ∑' γ, b γ * conj (d (f j) γ)
      map_add' := fun b b' ↦ by
        have h1 := Measure.ae_count_iff.1 (Lp.coeFn_add b b')
        rw [← (hs b j).tsum_add (hs b' j)]
        exact tsum_congr fun γ ↦ by rw [h1, Pi.add_apply, add_mul]
      map_smul' := fun z b ↦ by
        have h1 := Measure.ae_count_iff.1 (Lp.coeFn_smul z b)
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun γ ↦ by rw [h1, Pi.smul_apply, smul_eq_mul, mul_assoc] }
  have hψle : ∀ j b, ‖ψ₀ j b‖ ≤ D j * ‖b‖ := by
    intro j b
    have h1 : ‖ψ₀ j b‖ₑ ≤ D j * ‖b‖ₑ := eNorm_tsum_le_tsum_eNorm.trans (hbsum b j)
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm] at h1
    exact_mod_cast h1
  let ψ : ℕ → Lp ℂ 1 (Measure.count : Measure Γ) →L[ℂ] ℂ := fun j ↦
    (ψ₀ j).mkContinuous (D j) (hψle j)
  have hpw : ∀ b, ∃ C, ∀ j, ‖ψ j b‖ ≤ C := by
    intro b
    set g : E → ℂ := fun x ↦ ∑' γ, b γ * F γ x with hgdef
    have hg : g ∈ rangeSpace F 1 := by
      refine ⟨fun γ ↦ b γ, ?_, fun _ ↦ rfl⟩
      rw [lpNorm_eq_lpE, ← enorm_Lp_count, ← ofReal_norm]
      exact ENNReal.ofReal_lt_top
    have hψ : ∀ j, ψ j b = conj (∫ x, f j x * conj (g x)) := by
      intro j
      have hb : ∑' γ, ‖b γ‖ₑ ≠ ∞ := by
        rw [hbnorm, ← ofReal_norm]
        exact ENNReal.ofReal_ne_top
      rw [hgdef, h.integral_mul_conj_synthesis (hf j) hb, Complex.conj_tsum]
      exact tsum_congr fun γ ↦ by
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    obtain ⟨C, hC⟩ := hw g hg
    refine ⟨C, fun j ↦ ?_⟩
    rw [hψ, RCLike.norm_conj]
    exact hC j
  obtain ⟨C, hC⟩ := banach_steinhaus hpw
  have hδ : ∀ γ : Γ, MemLp (Pi.single γ (1 : ℂ) : Γ → ℂ) 1 Measure.count ∧
      (lpE 1 fun i ↦ ‖(Pi.single γ (1 : ℂ) : Γ → ℂ) i‖ₑ) = 1 := by
    intro γ
    have h1 : (lpE 1 fun i ↦ ‖(Pi.single γ (1 : ℂ) : Γ → ℂ) i‖ₑ) = 1 := by
      rw [lpE, ite_eq_right ENNReal.one_ne_top]
      simp only [ENNReal.toReal_one, ENNReal.rpow_one, one_div_one]
      rw [tsum_eq_single γ fun i hi ↦ by rw [Pi.single_eq_of_ne hi, eNorm_zero],
        Pi.single_eq_same, eNorm_one]
    exact ⟨memLp_count le_rfl (h1.trans_lt ENNReal.one_lt_top), h1⟩
  refine ⟨C.toNNReal, fun j γ ↦ ?_⟩
  change ‖d (f j) γ‖ ≤ _
  set e := (hδ γ).1.toLp _
  have he := Measure.ae_count_iff.1 (hδ γ).1.coeFn_toLp
  have h1 : ψ j e = conj (d (f j) γ) := by
    change (∑' i, e i * conj (d (f j) i)) = _
    rw [tsum_eq_single γ fun i hi ↦ by
      rw [he, Pi.single_eq_of_ne hi, zero_mul], he, Pi.single_eq_same, one_mul]
  have h2 : ‖e‖ = 1 := by
    have h3 : ‖e‖ₑ = 1 := by
      rw [enorm_Lp_count]
      simp only [e, he]
      exact (hδ γ).2
    rw [← toReal_eNorm, h3, ENNReal.toReal_one]
  have h3 := (ψ j).le_opNorm e
  rw [h1, h2, mul_one, RCLike.norm_conj] at h3
  exact h3.trans ((hC j).trans (Real.le_coe_toNNReal C))

/-- **Lemma 7.4.** Weak convergence of `f_j` in `σ(V^∞, V¹)` and `x_j → x` imply
`f_j(x_j) → f(x)`. -/
theorem tendsto_apply_of_weak (h : IsLocFrame Γ Θ F G K) {f : ℕ → E → ℂ} {f₀ : E → ℂ}
    (hf : ∀ j, f j ∈ rangeSpace F ∞) (hf₀ : f₀ ∈ rangeSpace F ∞)
    (hw : ∀ g ∈ rangeSpace F 1,
      Tendsto (fun j ↦ ∫ x, f j x * conj (g x)) atTop (𝓝 (∫ x, f₀ x * conj (g x))))
    {x : ℕ → E} {x₀ : E} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun j ↦ f j (x j)) atTop (𝓝 (f₀ x₀)) := by
  classical
  obtain ⟨N, hF, hG⟩ := h.exists_isLocFamily
  have := hF.relSep.countable
  obtain ⟨C, hdC⟩ := h.exists_coeff_bound_of_weak hf fun g hg ↦ by
    obtain ⟨B, hB⟩ := (hw g hg).norm.bddAbove_range
    exact ⟨B, fun j ↦ hB (mem_range_self j)⟩
  obtain ⟨C₁, hC₁⟩ := h.symm.exists_coeff_le
  set d : (E → ℂ) → Γ → ℂ := fun u γ ↦ ∫ x, u x * conj (F γ x)
  have hdfin : ∀ u : E → ℂ, Continuous u → eLpNorm u ∞ volume < ∞ →
      ∃ D : ℝ≥0, ∀ γ, ‖d u γ‖ₑ ≤ D := by
    intro u hu hfin
    have h1 : (lpE ∞ fun γ ↦ ‖d u γ‖ₑ) < ∞ :=
      (hC₁ ∞ le_top u hu.aestronglyMeasurable).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin)
    refine ⟨(lpE ∞ fun γ ↦ ‖d u γ‖ₑ).toNNReal, fun γ ↦ ?_⟩
    rw [ENNReal.coe_toNNReal h1.ne]
    exact le_lpE le_top (fun γ ↦ ‖d u γ‖ₑ) γ
  have hmem₀ := (h.mem_rangeSpace_iff le_top).1 hf₀
  obtain ⟨D₀, hD₀⟩ := hdfin f₀ hmem₀.1 hmem₀.2.1
  set M : ℝ≥0 := max C D₀
  have hdM : ∀ j γ, ‖d (f j) γ‖ ≤ M := fun j γ ↦
    (hdC j γ).trans (by exact_mod_cast le_max_left C D₀)
  have hd₀M : ∀ γ, ‖d f₀ γ‖ ≤ M := by
    intro γ
    have h1 : ‖d f₀ γ‖₊ ≤ D₀ := by
      have := hD₀ γ
      rw [eNorm_eq_nnNorm] at this
      exact_mod_cast this
    exact (show ‖d f₀ γ‖ ≤ D₀ from h1).trans (by exact_mod_cast le_max_right C D₀)
  have hlim : ∀ γ, Tendsto (fun j ↦ d (f j) γ) atTop (𝓝 (d f₀ γ)) := fun γ ↦ by
    refine hw (F γ) ((h.mem_rangeSpace_iff le_rfl).2 ⟨h.continuous_left γ, ?_,
      h.reproduces_left γ⟩)
    exact (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).1 (hF.memLp h.continuous_left le_rfl γ)
  have hexp : ∀ u : E → ℂ, u ∈ rangeSpace F ∞ → u = fun x ↦ ∑' γ, d u γ * G γ x := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := (h.mem_rangeSpace_iff le_top).1 hu
    exact funext (h.symm.eq_tsum_coeff le_top h1.aestronglyMeasurable h2 h3).2
  have hconv : TendstoLocallyUniformly f f₀ atTop := by
    have h1 := hG.tendstoLocallyUniformly_tsum (M := M)
      (d := fun j ↦ d (f j)) (d₀ := d f₀) hdM hd₀M hlim
    rwa [← funext fun j ↦ hexp (f j) (hf j), ← hexp f₀ hf₀] at h1
  exact hconv.tendsto_comp hmem₀.1.continuousAt hx

/-- **Theorem 7.5 (i).** -/
theorem isSamplingFor_of_isSamplingFor (h : IsLocFrame Γ Θ F G K) {Λ : Set E}
    (hΛ : IsRelativelySeparated Λ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hs : IsSamplingFor (rangeSpace F p) p Λ) : IsSamplingFor (rangeSpace F q) q Λ := by
  obtain ⟨W, hW, hWs⟩ := h.exists_envelope_of_isSamplingFor hΛ hp hs
  exact h.isSamplingFor_of_envelope hΛ hW hWs hq

/-- **Theorem 7.5 (ii).** -/
theorem isInterpolatingFor_of_isInterpolatingFor (h : IsLocFrame Γ Θ F G K) {Λ : Set E}
    (hΛ : IsRelativelySeparated Λ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hs : IsInterpolatingFor (rangeSpace F p) p Λ) :
    IsInterpolatingFor (rangeSpace F q) q Λ := by
  obtain ⟨W, l, hW, hl, hlW, hl1⟩ := h.exists_lagrange_of_isInterpolatingFor hΛ hp hs
  exact h.isInterpolatingFor_of_lagrange hΛ hW (fun a ↦ rangeSpace_mono le_rfl le_top (hl a))
    hlW hl1 hq

end IsLocFrame

end SD
