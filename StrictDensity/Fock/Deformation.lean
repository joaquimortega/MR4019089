/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.WeakLimits

/-!
# Stability under Lipschitz deformations

Theorem 1.4, with the compatibility hypothesis between the weight and the deformation that is
missing in the paper, and two cases in which it holds.

## Implementation notes

* NOTEBOOK (N-01): Theorem 1.4 is false as printed; `IsCompatibleDeformation` is assumed.
* For `p = ∞` in part (a) the set need not be relatively separated. No separated sampling subset is
  used: the characterization by weak limits (Theorem 5.3) holds for every set when `p = ∞`.
* The entire function in `IsCompatibleDeformation` depends on the radius, the error and the index,
  so the weak limit of `(Λ, φ)` is taken along a slow subsequence.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

variable {m M : ℝ} {φ : Cn n → ℝ} {Λ : Set (Cn n)} {τ : ℕ → Cn n → Cn n}

/-- Weak limits of a compatible deformation are weak limits of the original set and weight. Let
`a_j ∈ Λ` and `τ_{κj}(a_j) + ζ_j → v`. If the weights `φ(· - ζ_j) + Re H_j` converge to `ψ` and the
sets `τ_{κj}(Λ) + ζ_j` converge weakly to `Γ`, then `(Γ - v, ψ(· + v))` is a weak limit of
`(Λ, φ)`. -/
theorem isWeakLimit_of_isCompatibleDeformation (hτ : IsLipschitzDeformation τ Λ)
    (hc : IsCompatibleDeformation φ τ Λ) {ψ : Cn n → ℝ} (hψ : Continuous ψ) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) {a : ℕ → Cn n} (ha : ∀ j, a j ∈ Λ) {ζ : ℕ → Cn n} {H : ℕ → Cn n → ℂ}
    (hH : ∀ j, Differentiable ℂ (H j)) {v : Cn n}
    (hv : Tendsto (fun j ↦ τ (κ j) (a j) + ζ j) atTop (𝓝 v))
    (hw : TendstoLocallyUniformly (fun j z ↦ φ (z - ζ j) + (H j z).re) ψ atTop) {Γ : Set (Cn n)}
    (hΓ : WeakConv (fun j ↦ (fun b ↦ τ (κ j) b + ζ j) '' Λ) Γ) :
    IsWeakLimit φ Λ (fun z ↦ ψ (z + v)) ((fun x ↦ x + -v) '' Γ) := by
  have hev : ∀ i : ℕ, ∀ᶠ j in atTop, ∀ b ∈ Λ, ∃ G : Cn n → ℂ, Differentiable ℂ G ∧
      ∀ z ∈ ball (0 : Cn n) (i + 1), |φ (z + τ (κ j) b) - φ (z + b) - (G z).re| ≤ 1 / (i + 1) :=
    fun i ↦ hκ.tendsto_atTop.eventually (hc (i + 1) (1 / (i + 1)) (by positivity) (by positivity))
  obtain ⟨l, hl, hP⟩ := extraction_forall_of_eventually hev
  choose G hGd hG using fun i ↦ hP i (a (l i)) (ha (l i))
  set w : ℕ → Cn n := fun j ↦ τ (κ j) (a j) + ζ j with hwdef
  refine ⟨fun i ↦ -a (l i), fun i z ↦ G i z + H (l i) (z + w (l i)),
    fun i ↦ (hGd i).add ((hH (l i)).comp (differentiable_id.add_const _)), ?_, ?_⟩
  · rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball (0 : Cn n)
    set L : Set (Cn n) := closedBall 0 (R₀ + ‖v‖ + 1)
    have hL : IsCompact L := isCompact_closedBall _ _
    have hunif := Metric.tendstoUniformlyOn_iff.1
      (tendstoLocallyUniformly_iff_forall_isCompact.1 hw L hL) (ε / 3) (by positivity)
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
      (hL.uniformContinuousOn_of_continuous hψ.continuousOn) (ε / 3) (by positivity)
    have hwv : ∀ᶠ i in atTop, dist (w (l i)) v < min δ 1 :=
      Metric.tendsto_nhds.1 (hv.comp hl.tendsto_atTop) _ (lt_min hδ one_pos)
    have hsmall : ∀ᶠ i : ℕ in atTop, 1 / ((i : ℝ) + 1) < ε / 3 :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (by positivity)
    have hbig : ∀ᶠ i : ℕ in atTop, R₀ ≤ (i : ℝ) + 1 :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually_ge_atTop _
    filter_upwards [hl.tendsto_atTop.eventually hunif, hwv, hsmall, hbig] with i h1 h2 h3 h4 z hz
    have hzR : ‖z‖ < R₀ := mem_ball_zero_iff.1 (hR₀ hz)
    have hwn : ‖w (l i)‖ < ‖v‖ + 1 := by
      have := norm_le_norm_add_norm_sub' (w (l i)) v
      rw [← dist_eq_norm] at this
      linarith [h2.trans_le (min_le_right _ _)]
    have hx : z + w (l i) ∈ L := by
      rw [mem_closedBall_zero_iff]
      linarith [norm_add_le z (w (l i))]
    have hy : z + v ∈ L := by
      rw [mem_closedBall_zero_iff]
      linarith [norm_add_le z v]
    have e1 := h1 _ hx
    have e2 := huc _ hx _ hy (by rw [dist_add_left]; exact h2.trans_le (min_le_left _ _))
    have e3 := hG i z (mem_ball_zero_iff.2 (hzR.trans_le h4))
    have hshift : z + w (l i) - ζ (l i) = z + τ (κ (l i)) (a (l i)) := by
      simp only [hwdef]; abel
    rw [hshift, Real.dist_eq, abs_lt] at e1
    rw [Real.dist_eq, abs_lt] at e2 ⊢
    rw [abs_le] at e3
    rw [sub_neg_eq_add, add_re]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  · have h1 := (hΓ.subseq hl).add_tendsto ((hv.comp hl.tendsto_atTop).neg)
    have h2 : WeakConv (fun i ↦ (fun b ↦ τ (κ (l i)) b - τ (κ (l i)) (a (l i))) '' Λ)
        ((fun x ↦ x + -v) '' Γ) := by
      convert h1 using 2 with i
      rw [image_image]
      refine image_congr fun b _ ↦ ?_
      simp only [Function.comp, hwdef]
      abel
    simpa only [Function.comp, sub_eq_add_neg] using
      (hτ.weakConv_iff (k := fun i ↦ κ (l i)) (hκ.comp hl) (a := fun i ↦ a (l i))
        fun i ↦ ha (l i)).1 h2

/-- The case `p = ∞` of **Theorem 1.4 (a)**; the set need not be relatively separated. -/
theorem eventually_isSamplingSeq_top_deformation (hφ : IsWeight m M φ)
    (hτ : IsLipschitzDeformation τ Λ) (hc : IsCompatibleDeformation φ τ Λ)
    (h : IsSamplingSeq φ ∞ Λ) : ∀ᶠ j in atTop, IsSamplingSeq φ ∞ (τ j '' Λ) := by
  by_contra hcon
  obtain ⟨σ, hσ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  obtain ⟨k, ζ, H, ψ, Γ, hk, hH, hψ, hw, hΓ, hnu⟩ :=
    exists_limit_not_uniqueness (m := m) (M := M) (φ := fun _ ↦ φ) (fun _ ↦ hφ)
      (Λ := fun j ↦ τ (σ j) '' Λ) hbad
  set κ : ℕ → ℕ := fun j ↦ σ (k j)
  have hκ : StrictMono κ := hσ.comp hk
  have hΓ' : WeakConv (fun j ↦ (fun b ↦ τ (κ j) b + ζ j) '' Λ) Γ := by
    simpa only [image_image] using hΓ
  have hdense := isRelativelyDense_of_isSamplingSeq hφ le_top h
  obtain ⟨R, -, hR⟩ := hτ.exists_dist_lt hdense
  obtain ⟨a₀, ha₀, -⟩ := hdense.choose_spec.2 0
  have hch : ∀ j, ∃ a ∈ Λ, (∃ b ∈ Λ, dist (-ζ j) (τ (κ j) b) < R) →
      dist (-ζ j) (τ (κ j) a) < R := by
    intro j
    by_cases hj : ∃ b ∈ Λ, dist (-ζ j) (τ (κ j) b) < R
    · obtain ⟨b, hb, hbR⟩ := hj
      exact ⟨b, hb, fun _ ↦ hbR⟩
    · exact ⟨a₀, ha₀, fun h ↦ absurd h hj⟩
  choose a ha haR using hch
  have hbd : ∀ᶠ j in atTop, τ (κ j) (a j) + ζ j ∈ ball (0 : Cn n) R := by
    filter_upwards [hκ.tendsto_atTop.eventually hR] with j hj
    have := haR j (hj (-ζ j))
    rwa [dist_comm, dist_eq_norm, sub_neg_eq_add, ← mem_ball_zero_iff] at this
  obtain ⟨v, -, l, hl, hv⟩ := tendsto_subseq_of_frequently_bounded isBounded_ball hbd.frequently
  have hwl : TendstoLocallyUniformly (fun j z ↦ φ (z - ζ (l j)) + (H (l j) z).re) ψ atTop :=
    fun u hu x ↦ by
      obtain ⟨t, ht, hev⟩ := hw u hu x
      exact ⟨t, ht, hl.tendsto_atTop.eventually hev⟩
  have hlim := isWeakLimit_of_isCompatibleDeformation hτ hc hψ.continuous (κ := fun j ↦ κ (l j))
    (hκ.comp hl) (a := fun j ↦ a (l j)) (fun j ↦ ha (l j)) (ζ := fun j ↦ ζ (l j))
    (H := fun j ↦ H (l j)) (fun j ↦ hH (l j)) (v := v) hv hwl (hΓ'.subseq hl)
  have huniq := (isSamplingSeq_iff_forall_isWeakLimit hφ le_top (fun h ↦ absurd rfl h)).1 h _ _ hlim
  refine hnu fun f hf hf0 ↦ ?_
  have hg : MemFock (fun z ↦ ψ (z + v)) ∞ (fun z ↦ f (z + v)) := by
    refine ⟨hf.1.comp (differentiable_id.add_const v), lt_of_le_of_lt ?_ hf.2⟩
    simp only [fockNorm, ite_true]
    exact iSup_le fun z ↦ le_iSup (fun x ↦ ENNReal.ofReal (‖f x‖ * Real.exp (-ψ x))) (z + v)
  have h0 := huniq _ hg fun z hz ↦ by
    obtain ⟨x, hx, rfl⟩ := hz
    simpa only [neg_add_cancel_right] using hf0 x hx
  funext z
  simpa only [sub_add_cancel, Pi.zero_apply] using congrFun h0 (z - v)

/-- A gauge of the weight around any point, with a uniform bound and a uniform modulus of
continuity of the gauged weight. -/
theorem exists_gauge_modulus (hφ : IsWeight m M φ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ a : Cn n, ∃ H : Cn n → ℂ, Differentiable ℂ H ∧
      ∀ z ∈ ball (0 : Cn n) R, ∀ w : Cn n, dist w z ≤ δ →
        |φ (a + w) - (H w).re| ≤ C ∧
          |(φ (a + w) - (H w).re) - (φ (a + z) - (H z).re)| ≤ ε := by
  obtain ⟨C, hC⟩ := exists_global_gauge n M
  obtain ⟨δ, hδ, hmod⟩ := exists_modulus n M (C (R + 2)) hε
  refine ⟨C (R + 2), min δ (1 / 2), lt_min hδ (by norm_num), fun a ↦ ?_⟩
  obtain ⟨H, hH, hb⟩ := hC m φ hφ a
  refine ⟨H, hH, fun z hz w hwz ↦ ?_⟩
  rw [mem_ball_zero_iff] at hz
  have hw1 : dist w z ≤ 1 / 2 := hwz.trans (min_le_right _ _)
  have hwR : w ∈ ball (0 : Cn n) (R + 2) := by
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' w z
    rw [← dist_eq_norm] at this
    linarith
  refine ⟨hb _ w hwR, ?_⟩
  have hball : ∀ x ∈ ball (a + z) 2, |φ x - (H (x - a)).re| ≤ C (R + 2) := by
    intro x hx
    have hxa : x - a ∈ ball (0 : Cn n) (R + 2) := by
      rw [mem_ball_zero_iff]
      rw [mem_ball, dist_eq_norm] at hx
      have h1 := norm_le_norm_add_norm_sub' (x - a) z
      rw [show x - a - z = x - (a + z) by abel] at h1
      linarith
    simpa only [add_sub_cancel] using hb _ _ hxa
  have h := hmod m φ hφ (fun x ↦ H (x - a)) (hH.comp (differentiable_id.sub_const a)) (a + z)
    hball (a + w) (by rw [mem_ball, dist_add_left]; linarith) (a + z) (mem_ball_self one_pos)
    (by rw [dist_add_left]; exact hwz.trans (min_le_left _ _))
  simpa only [add_sub_cancel_left] using h

/-- **Theorem 1.4 (a)**, corrected. -/
theorem eventually_isSamplingSeq_deformation (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hτ : IsLipschitzDeformation τ Λ) (hc : IsCompatibleDeformation φ τ Λ)
    (h : IsSamplingSeq φ p Λ) :
    ∀ᶠ j in atTop, IsSamplingSeq φ p (τ j '' Λ) := by
  by_cases hp' : p = ∞
  · subst hp'
    exact eventually_isSamplingSeq_top_deformation hφ hτ hc h
  have hsep := isRelativelySeparated_of_isSamplingSeq hφ hp hp' h
  have htop : IsSamplingSeq φ ∞ Λ :=
    isSamplingSeq_of_isSamplingSeq hφ hp le_top (fun h ↦ absurd h hp') h
  obtain ⟨N, hN⟩ := hτ.exists_encard_le hsep
  filter_upwards [eventually_isSamplingSeq_top_deformation hφ hτ hc htop, hN] with j hj hNj
  exact isSamplingSeq_of_isSamplingSeq hφ le_top hp (fun _ ↦ ⟨N, hNj⟩) hj

/-- **Theorem 1.4 (b)**, corrected. -/
theorem eventually_isInterpolatingSeq_deformation (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hτ : IsLipschitzDeformation τ Λ) (hc : IsCompatibleDeformation φ τ Λ)
    (h : IsInterpolatingSeq φ p Λ) : ∀ᶠ j in atTop, IsInterpolatingSeq φ p (τ j '' Λ) := by
  have htop : IsInterpolatingSeq φ ∞ Λ := isInterpolatingSeq_of_isInterpolatingSeq hφ hp le_top h
  obtain ⟨δ, hδ, hsep⟩ := hτ.exists_le_dist (isSeparated_of_isInterpolatingSeq hφ le_top htop)
  suffices ∀ᶠ j in atTop, IsInterpolatingSeq φ ∞ (τ j '' Λ) from
    this.mono fun j hj ↦ isInterpolatingSeq_of_isInterpolatingSeq hφ le_top hp hj
  by_contra hcon
  obtain ⟨σ, hσ, hbad⟩ :=
    extraction_of_frequently_atTop ((not_eventually.1 hcon).and_eventually hsep)
  have hsepσ : ∀ j, ∀ x ∈ τ (σ j) '' Λ, ∀ y ∈ τ (σ j) '' Λ, x ≠ y → δ ≤ dist x y := by
    rintro j _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩ hne
    exact (hbad j).2 b hb b' hb' fun hbb ↦ hne (hbb ▸ rfl)
  have hdep : ∀ j : ℕ, ∃ c : (τ (σ j) '' Λ : Set (Cn n)) → ℂ, lpNorm ∞ c = 1 ∧
      ∀ z ∈ τ (σ j) '' Λ,
        ‖∑' a : (τ (σ j) '' Λ : Set (Cn n)), c a * normKernel φ z a‖ ≤ 1 / ((j : ℝ) + 1) := by
    intro j
    by_contra! hcon'
    refine (hbad j).1 (isInterpolatingSeq_of_boundedBelow hφ ⟨δ, hδ, hsepσ j⟩
      (ε := 1 / ((j : ℝ) + 1)) (by positivity) fun c hc1 ↦ ?_)
    obtain ⟨z, hz, hlt⟩ := hcon' c hc1
    exact ⟨z, hz, hlt.le⟩
  choose c hc1 hcz using hdep
  obtain ⟨k, a, H, ψ, Γ, c', hk, ha, hH, hψ, hw, hΓ, -, hc'top, hc'0, hc'z, -⟩ :=
    exists_limit_dependent (m := m) (M := M) (φ := fun _ ↦ φ) (fun _ ↦ hφ)
      (Λ := fun j ↦ τ (σ j) '' Λ) hδ hsepσ (c := c) hc1
      (ε := fun j ↦ 1 / ((j : ℝ) + 1)) tendsto_one_div_add_atTop_nhds_zero_nat hcz
  choose b hb hba using ha
  set κ : ℕ → ℕ := fun j ↦ σ (k j) with hκdef
  have hlim := isWeakLimit_of_isCompatibleDeformation hτ hc hψ.continuous (κ := κ) (hσ.comp hk)
    (a := b) hb (ζ := fun j ↦ -a j) (H := H) hH (v := 0)
    (tendsto_const_nhds.congr fun j ↦ by simp only [hκdef, hba, add_neg_cancel])
    (by simpa only [sub_neg_eq_add] using hw) (Γ := Γ)
    (by simpa only [image_image, ← sub_eq_add_neg] using hΓ)
  simp only [add_zero, neg_zero, image_id'] at hlim
  exact hc'0 (eq_zero_of_isInterpolatingSeq hψ
    (hlim.isInterpolatingSeq hφ le_top htop) hc'top hc'z)

/-- A deformation with uniformly small displacements is compatible with every weight. -/
theorem isCompatibleDeformation_of_displacement (hφ : IsWeight m M φ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ a ∈ Λ, ‖τ j a - a‖ ≤ ε) :
    IsCompatibleDeformation φ τ Λ := by
  intro R ε _ hε
  obtain ⟨C, δ, hδ, hg⟩ := exists_gauge_modulus hφ R hε
  filter_upwards [h δ hδ] with j hj a ha
  obtain ⟨H, hH, hb⟩ := hg a
  set d := τ j a - a with hd
  refine ⟨fun z ↦ H (z + d) - H z, (hH.comp (differentiable_id.add_const d)).sub hH,
    fun z hz ↦ ?_⟩
  have h1 := (hb z hz (z + d) (by rw [dist_self_add_left]; exact hj a ha)).2
  have e1 : a + (z + d) = z + τ j a := by rw [hd]; abel
  rw [e1, add_comm a z] at h1
  rw [sub_re]
  convert h1 using 2
  ring

/-- Dilations are Lipschitz deformations. -/
theorem isLipschitzDeformation_dilation {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 1))
    (Λ : Set (Cn n)) : IsLipschitzDeformation (fun j z ↦ (t j : ℂ) • z) Λ := by
  have htC : Tendsto (fun j ↦ (t j : ℂ)) atTop (𝓝 1) :=
    (continuous_ofReal.tendsto 1).comp ht
  refine ⟨fun a _ ↦ ?_, fun R ε hR hε ↦ ?_, fun R hR ↦ ⟨2 * R, by positivity, ?_⟩⟩
  · simpa only [one_smul] using htC.smul_const a
  · filter_upwards [Metric.tendsto_nhds.1 ht (ε / R) (div_pos hε hR)] with j hj a _ b _ hab
    have e : (t j : ℂ) • a - (t j : ℂ) • b - (a - b) = ((t j - 1 : ℝ) : ℂ) • (a - b) := by
      rw [ofReal_sub, ofReal_one, sub_smul, one_smul, smul_sub]
    rw [e, norm_smul, norm_real]
    rw [Real.dist_eq, ← Real.norm_eq_abs] at hj
    exact (mul_le_mul hj.le hab (norm_nonneg _) (div_pos hε hR).le).trans_eq
      (div_mul_cancel₀ ε hR.ne')
  · filter_upwards [ht.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)]
      with j hj a _ b _ hab
    rw [← smul_sub, norm_smul, norm_real, Real.norm_of_nonneg (by linarith)] at hab
    nlinarith [norm_nonneg (a - b)]

/-- Dilations are compatible with the `2`-homogeneous weights. -/
theorem isCompatibleDeformation_dilation (hφ : IsWeight m M φ)
    (hom : ∀ (s : ℝ) (z : Cn n), 0 < s → φ ((s : ℂ) • z) = s ^ 2 * φ z) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 1)) (Λ : Set (Cn n)) :
    IsCompatibleDeformation φ (fun j z ↦ (t j : ℂ) • z) Λ := by
  intro R ε _ hε
  obtain ⟨C, δ, hδ, hg⟩ := exists_gauge_modulus hφ R (half_pos hε)
  have h1 : Tendsto (fun j ↦ |t j ^ 2 - 1| * C) atTop (𝓝 0) := by
    simpa using (((ht.pow 2).sub_const 1).abs).mul_const C
  have h2 : Tendsto (fun j ↦ |(t j)⁻¹ - 1| * R) atTop (𝓝 0) := by
    simpa using (((ht.inv₀ one_ne_zero).sub_const 1).abs).mul_const R
  filter_upwards [ht.eventually_const_lt zero_lt_one, h1.eventually_le_const (half_pos hε),
    h2.eventually_le_const hδ] with j htj hj1 hj2 a _
  obtain ⟨H, hH, hb⟩ := hg a
  have htC : (t j : ℂ) ≠ 0 := ofReal_ne_zero.2 htj.ne'
  have hsm : Differentiable ℂ fun z : Cn n ↦ (t j : ℂ)⁻¹ • z := by fun_prop
  have hH' : Differentiable ℂ fun z : Cn n ↦ H ((t j : ℂ)⁻¹ • z) := hH.comp hsm
  refine ⟨fun z ↦ (t j : ℂ) ^ 2 * H ((t j : ℂ)⁻¹ • z) - H z,
    (hH'.const_mul _).sub hH, fun z hz ↦ ?_⟩
  set w := (t j : ℂ)⁻¹ • z with hwdef
  have hwz : dist w z ≤ δ := by
    have e : w - z = (((t j)⁻¹ - 1 : ℝ) : ℂ) • z := by
      rw [hwdef, ofReal_sub, ofReal_one, ofReal_inv, sub_smul, one_smul]
    rw [dist_eq_norm, e, norm_smul, norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hz).le (abs_nonneg _)).trans hj2
  obtain ⟨hC, hm⟩ := hb z hz w hwz
  have e1 : φ (z + (t j : ℂ) • a) = t j ^ 2 * φ (a + w) := by
    rw [← hom _ _ htj, smul_add, hwdef, smul_inv_smul₀ htC, add_comm]
  have e2 : ((t j : ℂ) ^ 2 * H w - H z).re = t j ^ 2 * (H w).re - (H z).re := by
    rw [← ofReal_pow, sub_re, re_ofReal_mul]
  have e3 : |(t j ^ 2 - 1) * (φ (a + w) - (H w).re)| ≤ ε / 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hC (abs_nonneg _)).trans hj1
  change |φ (z + (t j : ℂ) • a) - φ (z + a) - ((t j : ℂ) ^ 2 * H w - H z).re| ≤ ε
  rw [e1, e2, add_comm z a]
  calc _ = |(t j ^ 2 - 1) * (φ (a + w) - (H w).re)
          + ((φ (a + w) - (H w).re) - (φ (a + z) - (H z).re))| := by congr 1; ring
    _ ≤ ε / 2 + ε / 2 := (abs_add_le _ _).trans (add_le_add e3 hm)
    _ = ε := add_halves ε

end SD
