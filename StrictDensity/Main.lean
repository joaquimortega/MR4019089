/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.Deformation
public import StrictDensity.Fock.Strict
public import StrictDensity.Fock.Sharp
public import StrictDensity.Fock.Counterexample

/-!
# The theorems of the paper

The numbered results of K. Gröchenig, A. Haimi, J. Ortega-Cerdà, J. L. Romero, *Strict density
inequalities for sampling and interpolation in weighted spaces of holomorphic functions*
(MR4019089), in their order.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

namespace Paper

variable {m M : ℝ} {φ : Cn n → ℝ} {Λ : Set (Cn n)}

/-- **Theorem 1.1** (for all exponents; `ε < 1` is needed for `(1 - ε) φ` to be a weight). -/
theorem theorem_1_1 (hφ : IsWeight m M φ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ Λ : Set (Cn n), IsSeparated Λ ∧ ∀ p : ℝ≥0∞, 1 ≤ p →
      IsInterpolatingSeq (fun z ↦ (1 + ε) * φ z) p Λ ∧
        IsSamplingSeq (fun z ↦ (1 - ε) * φ z) p Λ :=
  exists_interpolating_and_sampling hφ hε hε1

/-- **Theorem 1.1**, formula (7). -/
theorem theorem_1_1_density [NeZero n] (hφ : IsWeight m M φ) :
    ⨅ (Λ : Set (Cn n)) (_ : IsSamplingSeq φ 2 Λ), upperDensity φ Λ = 1 ∧
      ⨆ (Λ : Set (Cn n)) (_ : IsInterpolatingSeq φ 2 Λ), lowerDensity φ Λ = 1 :=
  ⟨iInf_upperDensity_eq_one hφ, iSup_lowerDensity_eq_one hφ⟩

/-- **Theorem 1.2 (a)**, for `n ≥ 1`. -/
theorem theorem_1_2_a [NeZero n] (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : IsSamplingSeq φ p Λ) : 1 < lowerDensity φ Λ :=
  one_lt_lowerDensity hφ hp h

/-- **Theorem 1.2 (b)**, for `n ≥ 1`. -/
theorem theorem_1_2_b [NeZero n] (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : IsInterpolatingSeq φ p Λ) : upperDensity φ Λ < 1 :=
  upperDensity_lt_one hφ hp h

/-- **Corollary 1.3**, for `n ≥ 1`: no set is both sampling and interpolating, and no multiples of
reproducing kernels form a Riesz basis. -/
theorem corollary_1_3 [NeZero n] (hφ : IsWeight m M φ) (Λ : Set (Cn n)) :
    ¬ (IsSamplingSeq φ 2 Λ ∧ IsInterpolatingSeq φ 2 Λ) ∧
      ∀ a : Λ → ℂ, ¬ IsRieszBasisOfKernels φ Λ a :=
  ⟨not_isSamplingSeq_and_isInterpolatingSeq hφ (by norm_num) (by norm_num),
    not_isRieszBasisOfKernels hφ⟩

/-- **Theorem 1.4 (a)**, corrected: the deformation has to be compatible with the weight. -/
theorem theorem_1_4_a (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : 1 ≤ p) {τ : ℕ → Cn n → Cn n}
    (hτ : IsLipschitzDeformation τ Λ) (hc : IsCompatibleDeformation φ τ Λ)
    (h : IsSamplingSeq φ p Λ) : ∀ᶠ j in atTop, IsSamplingSeq φ p (τ j '' Λ) :=
  eventually_isSamplingSeq_deformation hφ hp hτ hc h

/-- **Theorem 1.4 (b)**, corrected. -/
theorem theorem_1_4_b (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : 1 ≤ p) {τ : ℕ → Cn n → Cn n}
    (hτ : IsLipschitzDeformation τ Λ) (hc : IsCompatibleDeformation φ τ Λ)
    (h : IsInterpolatingSeq φ p Λ) : ∀ᶠ j in atTop, IsInterpolatingSeq φ p (τ j '' Λ) :=
  eventually_isInterpolatingSeq_deformation hφ hp hτ hc h

/-- Theorem 1.4 as printed holds for dilations and `2`-homogeneous weights. -/
theorem theorem_1_4_homogeneous (hφ : IsWeight m M φ)
    (hom : ∀ (s : ℝ) (z : Cn n), 0 < s → φ ((s : ℂ) • z) = s ^ 2 * φ z) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 1)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (IsSamplingSeq φ p Λ →
        ∀ᶠ j in atTop, IsSamplingSeq φ p ((fun z ↦ (t j : ℂ) • z) '' Λ)) ∧
      (IsInterpolatingSeq φ p Λ →
        ∀ᶠ j in atTop, IsInterpolatingSeq φ p ((fun z ↦ (t j : ℂ) • z) '' Λ)) :=
  ⟨eventually_isSamplingSeq_deformation hφ hp (isLipschitzDeformation_dilation ht Λ)
      (isCompatibleDeformation_dilation hφ hom ht Λ),
    eventually_isInterpolatingSeq_deformation hφ hp (isLipschitzDeformation_dilation ht Λ)
      (isCompatibleDeformation_dilation hφ hom ht Λ)⟩

/-- **Theorem 1.4 as printed is false**, in both parts, already for dilations of the plane: the
hypothesis `IsCompatibleDeformation` cannot be omitted. -/
theorem theorem_1_4_printed_false :
    ∃ φ : Cn 1 → ℝ, IsWeight 1 4 φ ∧
      (∃ Λ : Set (Cn 1), IsSamplingSeq φ 2 Λ ∧
        IsLipschitzDeformation (fun (j : ℕ) z ↦ ((1 + 1 / (j + 1 : ℝ) : ℝ) : ℂ) • z) Λ ∧
        ∀ j : ℕ, ¬ IsSamplingSeq φ 2 ((fun z ↦ ((1 + 1 / (j + 1 : ℝ) : ℝ) : ℂ) • z) '' Λ)) ∧
      ∃ Λ : Set (Cn 1), IsInterpolatingSeq φ 2 Λ ∧
        IsLipschitzDeformation (fun (j : ℕ) z ↦ ((1 + 1 / (j + 1 : ℝ) : ℝ) : ℂ) • z) Λ ∧
        ∀ᶠ j : ℕ in atTop,
          ¬ IsInterpolatingSeq φ 2 ((fun z ↦ ((1 + 1 / (j + 1 : ℝ) : ℝ) : ℂ) • z) '' Λ) :=
  exists_weight_not_stable

/-- Existence and uniqueness of the reproducing kernel, and its bounds (10) and (11). -/
theorem kernel_bounds (n : ℕ) {m : ℝ} (hm : 0 < m) (M : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ φ : Cn n → ℝ, IsWeight m M φ →
      IsReproducingKernel φ (fockKernel φ) ∧ (∀ K, IsReproducingKernel φ K → K = fockKernel φ) ∧
      (∀ z, c ≤ (fockKernel φ z z).re * Real.exp (-2 * φ z)) ∧
      ∀ z w, ‖fockKernel φ z w‖ * Real.exp (-φ z - φ w) ≤ C * Real.exp (-c * ‖z - w‖) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_kernel_bounds n hm M
  exact ⟨c, C, hc, hC, fun φ hφ ↦ ⟨isReproducingKernel_fockKernel hφ,
    fun K hK ↦ hK.eq hφ.continuous (isReproducingKernel_fockKernel hφ), h φ hφ⟩⟩

/-- **Theorem 2.1.** -/
theorem theorem_2_1 [NeZero n] (hφ : IsWeight m M φ) :
    (IsSamplingSeq φ 2 Λ → 1 ≤ lowerDensity φ Λ) ∧
      (IsInterpolatingSeq φ 2 Λ → upperDensity φ Λ ≤ 1) :=
  ⟨one_le_lowerDensity hφ, upperDensity_le_one hφ⟩

/-- **Corollary 2.3** (for all exponents). -/
theorem corollary_2_3 (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : 1 ≤ p) (h : IsSamplingSeq φ p Λ) :
    IsRelativelyDense Λ :=
  isRelativelyDense_of_isSamplingSeq hφ hp h

/-- **Lemma 2.4**, for `θ = √-1 ∂∂̄φ`. -/
theorem lemma_2_4 (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m M : ℝ) (φ : Cn n → ℝ), 0 ≤ M → IsWeight m M φ →
      ∃ H : Cn n → ℂ, Differentiable ℂ H ∧
        ∀ z, |φ z - (H z).re| ≤ C * M * (1 + ‖z‖) ^ 2 * Real.log (2 + ‖z‖) :=
  exists_gauge_growth n

/-- **Proposition 2.6.** -/
theorem proposition_2_6 (n : ℕ) (m M : ℝ) :
    ∃ C : ℝ, ∀ φ : Cn n → ℝ, IsWeight m M φ → ∃ ψ : Cn n → ℝ, IsWeight m M ψ ∧
      (∀ z, |ψ z| ≤ C * (1 + ‖z‖) ^ 2 * Real.log (2 + ‖z‖)) ∧
      ∀ Λ : Set (Cn n),
        (∀ p : ℝ≥0∞, (IsSamplingSeq ψ p Λ ↔ IsSamplingSeq φ p Λ) ∧
          (IsInterpolatingSeq ψ p Λ ↔ IsInterpolatingSeq φ p Λ)) ∧
        upperDensity ψ Λ = upperDensity φ Λ ∧ lowerDensity ψ Λ = lowerDensity φ Λ := by
  obtain ⟨C, -, hC⟩ := exists_gauge_growth n
  refine ⟨C * max M 0, fun φ hφ ↦ ?_⟩
  obtain ⟨H, hH, hb⟩ := hC m (max M 0) φ (le_max_right _ _)
    (IsWeight_mono hφ hφ.pos le_rfl (le_max_left _ _))
  have hψ : (fun z ↦ φ z + ((-H) z).re) = fun z ↦ φ (z - 0) + ((-H) z).re := by simp
  refine ⟨fun z ↦ φ z + ((-H) z).re, hψ ▸ IsWeight_translate hφ 0 hH.neg, fun z ↦ ?_,
    fun Λ ↦ ⟨fun p ↦ ?_, density_gauge hφ hH.neg Λ⟩⟩
  · simpa [← sub_eq_add_neg] using hb z
  · have hΛ : (fun a : Cn n ↦ a + 0) '' Λ = Λ := by simp
    have h1 := isSamplingSeq_translate_iff 0 hH.neg φ p Λ
    have h2 := isInterpolatingSeq_translate_iff 0 hH.neg φ p Λ
    rw [hΛ, ← hψ] at h1 h2
    exact ⟨h1, h2⟩

/-- **Lemma 3.1**, formula (14). Formula (15), which is false for radii below `1`, is replaced by
the equicontinuity of `|f| e^{-φ}`, `SD.exists_abs_sub_le`. -/
theorem lemma_3_1 (n : ℕ) (M : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ (m : ℝ) (φ : Cn n → ℝ), IsWeight m M φ → ∀ (f : Cn n → ℂ) (z : Cn n),
      DifferentiableOn ℂ f (ball z 1) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ^ p ≤
          C * ∫⁻ w in ball z 1, ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ^ p :=
  exists_submean n M one_pos (by linarith)

/-- **Corollary 3.2.** -/
theorem corollary_3_2 (n : ℕ) (M : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ (m : ℝ) (φ : Cn n → ℝ), IsWeight m M φ → ∀ (Λ : Set (Cn n)) (N : ℕ),
      (∀ x, (Λ ∩ ball x 1).encard ≤ N) → ∀ f : Cn n → ℂ, DifferentiableOn ℂ f (thickening 1 Λ) →
        (∑' a : Λ, ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ^ p) ^ (1 / p) ≤
          C * N * (∫⁻ w in thickening 1 Λ,
            ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ^ p) ^ (1 / p) :=
  exists_bessel n M hp

/-- **Corollary 3.3.** -/
theorem corollary_3_3 (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : IsInterpolatingSeq φ p Λ) : IsSeparated Λ :=
  isSeparated_of_isInterpolatingSeq hφ hp h

/-- **Theorem 3.4.** In (a), for `p = ∞`, the set has to be relatively separated. -/
theorem theorem_3_4 (hφ : IsWeight m M φ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ((p = ∞ → IsRelativelySeparated Λ) → IsSamplingSeq φ p Λ → IsSamplingSeq φ q Λ) ∧
      (IsInterpolatingSeq φ p Λ → IsInterpolatingSeq φ q Λ) :=
  ⟨isSamplingSeq_of_isSamplingSeq hφ hp hq, isInterpolatingSeq_of_isInterpolatingSeq hφ hp hq⟩

/-- **Lemma 3.5.** -/
theorem lemma_3_5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {τ : ℕ → E → E} {Λ Γ : Set E} (h : IsLipschitzDeformation τ Λ) :
    (∀ a : ℕ → E, (∀ j, a j ∈ Λ) → WeakConv (fun j ↦ (fun b ↦ τ j b - τ j (a j)) '' Λ) Γ →
        IsWeakLimitSet Λ Γ) ∧
      (IsRelativelyDense Λ → ∀ x : ℕ → E, WeakConv (fun j ↦ (fun b ↦ τ j b - x j) '' Λ) Γ →
        IsWeakLimitSet Λ Γ) :=
  ⟨fun _ ha hΓ ↦ h.isWeakLimitSet ha hΓ,
    fun hΛ _ hΓ ↦ h.isWeakLimitSet_of_isRelativelyDense hΛ hΓ⟩

/-- **Proposition 4.1.** -/
theorem proposition_4_1 (n : ℕ) (m M : ℝ) :
    ∃ C : ℝ, ∀ φ : Cn n → ℝ, IsWeight m M φ → ∀ ζ : ℕ → Cn n,
      ∃ (k : ℕ → ℕ) (H : ℕ → Cn n → ℂ) (ψ : Cn n → ℝ), StrictMono k ∧
        (∀ j, Differentiable ℂ (H j)) ∧ IsWeight m M ψ ∧
        (∀ j z, |φ (z - ζ (k j)) + (H j z).re| ≤ C * (1 + ‖z‖) ^ 2 * Real.log (2 + ‖z‖)) ∧
        (∀ z, |ψ z| ≤ C * (1 + ‖z‖) ^ 2 * Real.log (2 + ‖z‖)) ∧
        TendstoLocallyUniformly (fun j z ↦ φ (z - ζ (k j)) + (H j z).re) ψ atTop ∧
        TendstoLocallyUniformly
          (fun j (q : Cn n × Cn n) ↦
            fockKernel (fun z ↦ φ (z - ζ (k j)) + (H j z).re) q.1 q.2)
          (fun q ↦ fockKernel ψ q.1 q.2) atTop :=
  exists_subseq_translate n m M

/-- **Proposition 4.2.** -/
theorem proposition_4_2 (hφ : IsWeight m M φ) :
    TendstoUniformly
        (fun (δ : ℝ) z ↦ (fockKernel (fun x ↦ (1 + δ) * φ x) z z).re *
          Real.exp (-2 * ((1 + δ) * φ z)))
        (fun z ↦ (fockKernel φ z z).re * Real.exp (-2 * φ z)) (𝓝 0) ∧
      TendstoUniformly
        (fun (δ : ℝ) z ↦ (fockKernel (fun x ↦ (1 + δ) * φ x) z z).re *
          Real.exp (-2 * ((1 + δ) * φ z)) / ((fockKernel φ z z).re * Real.exp (-2 * φ z)))
        (fun _ ↦ 1) (𝓝 0) :=
  tendstoUniformly_diagonal hφ

/-- **Propositions 5.1 and 5.2.** -/
theorem proposition_5_1_5_2 (hφ : IsWeight m M φ) {ψ : Cn n → ℝ} {Γ : Set (Cn n)}
    (hlim : IsWeakLimit φ Λ ψ Γ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (IsSamplingSeq φ p Λ → IsSamplingSeq ψ p Γ) ∧
      (IsInterpolatingSeq φ p Λ → IsInterpolatingSeq ψ p Γ) :=
  ⟨hlim.isSamplingSeq hφ hp, hlim.isInterpolatingSeq hφ hp⟩

/-- **Theorem 5.3.** -/
theorem theorem_5_3 (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hΛ : p ≠ ∞ → IsRelativelySeparated Λ) :
    IsSamplingSeq φ p Λ ↔ ∀ ψ Γ, IsWeakLimit φ Λ ψ Γ → IsUniquenessSet ψ Γ :=
  isSamplingSeq_iff_forall_isWeakLimit hφ hp hΛ

/-- **Lemma 5.4.** -/
theorem lemma_5_4 (hφ : IsWeight m M φ) {Λ : ℕ → Set (Cn n)} {δ : ℝ} (hδ : 0 < δ)
    (hΛ : ∀ j, ∀ a ∈ Λ j, ∀ b ∈ Λ j, a ≠ b → δ ≤ dist a b) {c : ∀ j, Λ j → ℂ}
    (hc : ∀ j, lpNorm ∞ (c j) = 1)
    (h : Tendsto (fun j ↦ ⨆ z, ‖∑' a : Λ j, c j a * normKernel φ z a‖ₑ) atTop (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (a : ℕ → Cn n) (H : ℕ → Cn n → ℂ) (ψ : Cn n → ℝ) (Γ : Set (Cn n))
      (c' : Γ → ℂ), StrictMono k ∧ (∀ j, a j ∈ Λ (k j)) ∧ (∀ j, Differentiable ℂ (H j)) ∧
      IsWeight m M ψ ∧ TendstoLocallyUniformly (fun j z ↦ φ (z + a j) + (H j z).re) ψ atTop ∧
      WeakConv (fun j ↦ (fun b ↦ b - a j) '' Λ (k j)) Γ ∧ IsSeparated Γ ∧
      lpNorm ∞ c' < ∞ ∧ c' ≠ 0 ∧ ∀ z, ∑' b : Γ, c' b * normKernel ψ z b = 0 := by
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds zero_lt_one))
  have hfin (j : ℕ) : (⨆ z, ‖∑' a : Λ (j + j₀), c (j + j₀) a * normKernel φ z a‖ₑ) ≠ ∞ :=
    ne_top_of_lt (hj₀ _ (Nat.le_add_left _ _))
  have hε : Tendsto (fun j ↦ (⨆ z, ‖∑' a : Λ (j + j₀), c (j + j₀) a *
      normKernel φ z a‖ₑ).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h.comp (tendsto_add_atTop_nat j₀))
  have hbd (j : ℕ) (z : Cn n) : ‖∑' a : Λ (j + j₀), c (j + j₀) a * normKernel φ z a‖ ≤
      (⨆ z, ‖∑' a : Λ (j + j₀), c (j + j₀) a * normKernel φ z a‖ₑ).toReal := by
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono (hfin j)
      (le_iSup (fun z ↦ ‖∑' a : Λ (j + j₀), c (j + j₀) a * normKernel φ z a‖ₑ) z)
  obtain ⟨k, a, H, ψ, Γ, c', hk, ha, hH, hψ, hlim, hW, hsep, hc', hc0, -, hv⟩ :=
    exists_limit_dependent (φ := fun _ ↦ φ) (fun _ ↦ hφ) (Λ := fun j ↦ Λ (j + j₀)) hδ
      (fun j ↦ hΛ _) (c := fun j ↦ c (j + j₀)) (fun j ↦ hc _) hε (fun j z _ ↦ hbd j z)
  exact ⟨fun j ↦ k j + j₀, a, H, ψ, Γ, c', hk.add_const j₀, ha, hH, hψ, hlim, hW, hsep, hc', hc0,
    hv hbd⟩

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Theorem 7.1.** -/
theorem theorem_7_1 {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) (N : ℕ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ Λ Γ : Set E, (∀ x, (Λ ∩ ball x 1).encard ≤ N) → (∀ x, (Γ ∩ ball x 1).encard ≤ N) →
      ∀ (A : Λ → Γ → ℂ) (P : Γ → Γ → ℂ), (∀ i j, ‖A i j‖ₑ ≤ Θ (i - j)) →
      (∀ i j, ‖P i j‖ₑ ≤ Θ (i - j)) → (∀ i j, ∑' l, P i l * P l j = P i j) →
      ∀ p : ℝ≥0∞, 1 ≤ p →
      (∀ c : Γ → ℂ, lpNorm p c < ∞ → lpNorm p (fun i ↦ ∑' j, P i j * c j) ≤
        K * lpNorm p fun l ↦ ∑' i, A l i * ∑' j, P i j * c j) →
      ∀ q : ℝ≥0∞, 1 ≤ q → ∀ c : Γ → ℂ, lpNorm q c < ∞ →
        lpNorm q (fun i ↦ ∑' j, P i j * c j) ≤
          C * lpNorm q fun l ↦ ∑' i, A l i * ∑' j, P i j * c j :=
  exists_boundedBelow_range hΘ N K

variable {V : Submodule ℂ (Lp ℂ 2 (volume : Measure E))} {Γ : Set E} {Θ : E → ℝ≥0∞}
  {F : Γ → E → ℂ}

/-- **Lemma 7.4.** -/
theorem lemma_7_4 (h : IsLocalizedFrame V Γ Θ F) {f : ℕ → E → ℂ} {f₀ : E → ℂ}
    (hf : ∀ j, f j ∈ rangeSpace F ∞) (hf₀ : f₀ ∈ rangeSpace F ∞)
    (hw : ∀ g ∈ rangeSpace F 1,
      Tendsto (fun j ↦ ∫ x, f j x * conj (g x)) atTop (𝓝 (∫ x, f₀ x * conj (g x))))
    {x : ℕ → E} {x₀ : E} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun j ↦ f j (x j)) atTop (𝓝 (f₀ x₀)) := by
  obtain ⟨Θ', G, K, hK, -⟩ := h.exists_isLocFrame
  exact hK.tendsto_apply_of_weak hf hf₀ hw hx

/-- **Theorem 7.5.** -/
theorem theorem_7_5 (h : IsLocalizedFrame V Γ Θ F) {Λ : Set E} (hΛ : IsRelativelySeparated Λ)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (IsSamplingFor (rangeSpace F p) p Λ → IsSamplingFor (rangeSpace F q) q Λ) ∧
      (IsInterpolatingFor (rangeSpace F p) p Λ → IsInterpolatingFor (rangeSpace F q) q Λ) := by
  obtain ⟨Θ', G, K, hK, -⟩ := h.exists_isLocFrame
  exact ⟨hK.isSamplingFor_of_isSamplingFor hΛ hp hq,
    hK.isInterpolatingFor_of_isInterpolatingFor hΛ hp hq⟩

/-- **Theorem 7.6.** -/
theorem theorem_7_6 (h : IsLocalizedFrame V Γ Θ F) (hu : IsUniformlyLocalized F) :
    ∃ (Λ : Set E) (l : Λ → E → ℂ), IsSeparated Λ ∧ (∀ a, l a ∈ rangeSpace F ∞) ∧
      (∀ a, eLpNorm (l a) ∞ volume = 1) ∧
      (open scoped Classical in ∀ a b : Λ, l a b = if a = b then 1 else 0) ∧
      ∀ f ∈ rangeSpace F 1, eLpNorm f ∞ volume ≤ ∑' a : Λ, ‖f a‖ₑ := by
  obtain ⟨Θ', G, K, hK, -⟩ := h.exists_isLocFrame
  exact hK.exists_fekete_set hu

end Abstract

/-- **Proposition 7.7.** -/
theorem proposition_7_7 (hφ : IsWeight m M φ) :
    ∃ (Γ : Set (Cn n)) (Θ : Cn n → ℝ≥0∞) (F : Γ → Cn n → ℂ),
      IsLocalizedFrame (fockSubmodule φ) Γ Θ F ∧ IsUniformlyLocalized F ∧
      ∀ p : ℝ≥0∞, 1 ≤ p →
        rangeSpace F p = {f | ∃ g, MemFock φ p g ∧ f = fun z ↦ g z * (Real.exp (-φ z) : ℂ)} :=
  exists_isLocalizedFrame hφ

end Paper

end SD
