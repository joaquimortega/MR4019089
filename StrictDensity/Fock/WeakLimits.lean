/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.WeakLimits.Sampling

/-!
# Sampling and interpolation under weak limits

Propositions 5.1 and 5.2, the characterization of sampling sets (Theorem 5.3) and Lemma 5.4. The
compactness arguments of Sections 5 and 6 are stated for sequences of weights and of sets, which
covers deformations of the set and of the weight.

## Implementation notes

* The main step of Proposition 5.1 is `isSamplingSeq_of_weakConv` (`WeakLimits/Sampling.lean`): the
  envelope inequality passes to the limit, where the paper argues by contradiction in `L²`; the
  truncated reproducing formula replaces the cut-off and correction (`exists_truncation`).
* Theorem 3.4 is used to reduce Propositions 5.1 and 5.2 to `p = ∞`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

variable {m M : ℝ}

/-- **Proposition 5.1.** -/
theorem IsWeakLimit.isSamplingSeq {φ ψ : Cn n → ℝ} (hφ : IsWeight m M φ) {Λ Γ : Set (Cn n)}
    (hlim : IsWeakLimit φ Λ ψ Γ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : IsSamplingSeq φ p Λ) : IsSamplingSeq ψ p Γ := by
  obtain ⟨ζ, H, hH, ht, hconv⟩ := hlim
  have hψ : IsWeight m M ψ :=
    isWeight_of_tendsto (fun j ↦ IsWeight_translate hφ (ζ j) (hH j)) ht
  rcases eq_or_ne p ∞ with rfl | hp'
  swap
  · exact isSamplingSeq_of_weakConv hφ (isRelativelySeparated_of_isSamplingSeq hφ hp hp' h)
      (isSamplingSeq_of_isSamplingSeq hφ hp le_top (fun h ↦ absurd h hp') h) hH ht hconv hp
  obtain ⟨Λ₀, hsub, hsep, h0⟩ := exists_separated_isSamplingSeq_subset hφ h
  obtain ⟨k, Γ₀, hk, -, hconv0⟩ := exists_subseq_weakConv fun j ↦ (fun a ↦ a + ζ j) '' Λ₀
  have hΓ₀ : Γ₀ ⊆ closure Γ := by
    intro a ha
    obtain ⟨x, hx, hxa⟩ := hconv0.exists_tendsto ha
    refine (hconv.subseq hk).mem_closure (x := x) ?_ hxa
    exact (hx.mono fun j hj ↦ image_mono hsub hj).frequently
  have hs0 : IsSamplingSeq ψ ∞ Γ₀ :=
    isSamplingSeq_of_weakConv hφ hsep.isRelativelySeparated h0 (fun j ↦ hH (k j))
      (tendstoLocallyUniformly_subseq ht hk.tendsto_atTop) hconv0 le_top
  obtain ⟨C, hC⟩ := isSamplingSeq_top_of_subset hs0 hΓ₀
  refine ⟨C, fun f hf ↦ ?_⟩
  have hle : seqNorm ψ ∞ (closure Γ) f ≤ seqNorm ψ ∞ Γ f := by
    rw [seqNorm, seqNorm, ite_eq_left rfl, ite_eq_left rfl]
    refine iSup₂_le fun a ha ↦ ?_
    have hcont : Continuous fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-ψ z)) :=
      ENNReal.continuous_ofReal.comp
        (hf.1.continuous.norm.mul (Real.continuous_exp.comp hψ.continuous.neg))
    exact closure_minimal (fun x hx ↦ le_iSup₂ (f := fun s (_ : s ∈ Γ) ↦
      ENNReal.ofReal (‖f s‖ * Real.exp (-ψ s))) x hx) (isClosed_le hcont continuous_const) ha
  refine ⟨(hC f hf).1.trans (mul_le_mul' le_rfl hle), le_trans ?_ (hC f hf).2⟩
  rw [seqNorm, seqNorm, ite_eq_left rfl, ite_eq_left rfl]
  exact iSup₂_le fun a ha ↦ le_iSup₂ (f := fun s (_ : s ∈ closure Γ) ↦
    ENNReal.ofReal (‖f s‖ * Real.exp (-ψ s))) a (subset_closure ha)

/-- Interpolation with a uniform constant for the translates of a weight and a set. -/
private theorem exists_interpolant_translate {φ : Cn n → ℝ} {Λ : Set (Cn n)} {C : ℝ≥0}
    (hC : ∀ a : Cn n → ℂ, seqNorm φ ∞ Λ a < ∞ → ∃ f, MemFock φ ∞ f ∧
      fockNorm φ ∞ f ≤ C * seqNorm φ ∞ Λ a ∧ ∀ z ∈ Λ, f z = a z)
    (ζ : Cn n) {H : Cn n → ℂ} (hH : Differentiable ℂ H) {S : ℝ} (hS0 : 0 ≤ S) {a : Cn n → ℂ}
    (ha : ∀ x ∈ (fun a ↦ a + ζ) '' Λ, ‖a x‖ * Real.exp (-(φ (x - ζ) + (H x).re)) ≤ S) :
    ∃ F : Cn n → ℂ, Differentiable ℂ F ∧
      (∀ z, ‖F z‖ * Real.exp (-(φ (z - ζ) + (H z).re)) ≤ C * S) ∧
      ∀ x ∈ (fun a ↦ a + ζ) '' Λ, F x = a x := by
  set a' : Cn n → ℂ := fun x ↦ cexp (-H (x + ζ)) * a (x + ζ) with ha'
  have haa : (fun z ↦ cexp (H z) * a' (z - ζ)) = a := by
    funext z
    simp only [ha', sub_add_cancel]
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hseq : seqNorm φ ∞ Λ a' ≤ ENNReal.ofReal S := by
    rw [← seqNorm_exp_mul_comp_sub φ ∞ ζ H a' Λ, haa, seqNorm, ite_eq_left rfl]
    exact iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal (ha x hx)
  obtain ⟨f, hf, hfn, hfa⟩ := hC a' (hseq.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨fun z ↦ cexp (H z) * f (z - ζ),
    (hH).cexp.mul (hf.1.comp (differentiable_id.sub_const _)), fun z ↦ ?_, ?_⟩
  · have h1 : fockNorm ((fun z ↦ φ (z - ζ) + (H z).re)) ∞ (fun z ↦ cexp (H z) * f (z - ζ)) ≤
        ENNReal.ofReal (C * S) := by
      rw [fockNorm_exp_mul_comp_sub, ENNReal.ofReal_mul C.coe_nonneg,
        ENNReal.ofReal_coe_nnreal]
      exact hfn.trans (mul_le_mul' le_rfl hseq)
    rw [fockNorm, ite_eq_left rfl] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg hS0)).1
      ((le_iSup (fun z ↦ ENNReal.ofReal (‖cexp (H z) * f (z - ζ)‖ *
        Real.exp (-(fun z ↦ φ (z - ζ) + (H z).re) z))) z).trans h1)
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := congrFun haa (x + ζ)
    simp only [add_sub_cancel_right] at h1 ⊢
    rw [hfa x hx, h1]

/-- Interpolation on finite subsets of the weak limit `Γ`, from a uniformly bounded solution of
the interpolation problem on the sets that converge to `Γ`. -/
private theorem exists_interpolant_finset {ψs : ℕ → Cn n → ℝ} {ψ : Cn n → ℝ}
    (hψw : ∀ j, IsWeight m M (ψs j)) (hψ : IsWeight m M ψ)
    (ht : TendstoLocallyUniformly ψs ψ atTop) {Λs : ℕ → Set (Cn n)} {Γ : Set (Cn n)}
    {y : Γ → ℕ → Cn n} (hy : ∀ γ, ∀ᶠ j in atTop, y γ j ∈ Λs j)
    (hyt : ∀ γ : Γ, Tendsto (y γ) atTop (𝓝 γ)) {b : Cn n → ℂ} {S B : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ γ ∈ Γ, ‖b γ‖ * Real.exp (-ψ γ) ≤ S)
    (hsolve : ∀ j, ∀ a : Cn n → ℂ, (∀ x ∈ Λs j, ‖a x‖ * Real.exp (-ψs j x) ≤ S) →
      ∃ F : Cn n → ℂ, Differentiable ℂ F ∧ (∀ z, ‖F z‖ * Real.exp (-ψs j z) ≤ B) ∧
        ∀ x ∈ Λs j, F x = a x)
    (T : Finset Γ) : ∃ g : Cn n → ℂ, Differentiable ℂ g ∧
      (∀ z, ‖g z‖ * Real.exp (-ψ z) ≤ B) ∧ ∀ γ ∈ T, g γ = b γ := by
  have hev : ∀ᶠ j in atTop, (∀ γ ∈ T, y γ j ∈ Λs j) ∧
      ∀ γ ∈ T, ∀ γ' ∈ T, y γ j = y γ' j → γ = γ' := by
    refine (T.eventually_all.2 fun γ _ ↦ hy γ).and ?_
    refine T.eventually_all.2 fun γ _ ↦ T.eventually_all.2 fun γ' _ ↦ ?_
    by_cases h : γ = γ'
    · exact Eventually.of_forall fun _ _ ↦ h
    have hd := (hyt γ).dist (hyt γ')
    filter_upwards [hd.eventually_const_lt (dist_pos.2 fun h' ↦ h (Subtype.ext h'))]
      with j hj heq
    rw [heq, dist_self] at hj
    exact absurd hj (lt_irrefl _)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hev
  have hF : ∀ i, ∃ F : Cn n → ℂ, Differentiable ℂ F ∧
      (∀ z, ‖F z‖ * Real.exp (-ψs (i + j₀) z) ≤ B) ∧
      ∀ γ ∈ T, F (y γ (i + j₀)) =
        b γ * (Real.exp (ψs (i + j₀) (y γ (i + j₀)) - ψ γ) : ℂ) := by
    intro i
    set j := i + j₀
    obtain ⟨hmem, hinj⟩ := hj₀ j (Nat.le_add_left _ _)
    classical
    set a : Cn n → ℂ := fun x ↦ ∑ γ ∈ T,
      if x = y γ j then b γ * (Real.exp (ψs j (y γ j) - ψ γ) : ℂ) else 0 with ha
    have haval : ∀ γ ∈ T, a (y γ j) = b γ * (Real.exp (ψs j (y γ j) - ψ γ) : ℂ) := by
      intro γ hγ
      simp only [ha]
      rw [Finset.sum_eq_single_of_mem γ hγ fun γ' hγ' hne ↦
        ite_eq_right fun h ↦ hne (hinj γ' hγ' γ hγ h.symm), ite_eq_left rfl]
    have habd : ∀ x, ‖a x‖ * Real.exp (-ψs j x) ≤ S := by
      intro x
      by_cases hx : ∃ γ ∈ T, x = y γ j
      · obtain ⟨γ, hγ, rfl⟩ := hx
        rw [haval γ hγ, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, mul_assoc,
          ← Real.exp_add]
        refine le_of_eq_of_le ?_ (hS γ γ.property)
        congr 2
        ring
      · have : a x = 0 := Finset.sum_eq_zero fun γ hγ ↦ ite_eq_right fun h ↦ hx ⟨γ, hγ, h⟩
        rw [this, norm_zero, zero_mul]
        exact hS0
    obtain ⟨F, hF, hFb, hFa⟩ := hsolve j a fun x _ ↦ habd x
    exact ⟨F, hF, hFb, fun γ hγ ↦ (hFa _ (hmem γ hγ)).trans (haval γ hγ)⟩
  choose F hF hFb hFa using hF
  have htj := tendstoLocallyUniformly_subseq ht (tendsto_add_atTop_nat j₀)
  obtain ⟨k, g, hk, hg, hgb, hgt⟩ := exists_subseq_memFock (fun i ↦ hψw (i + j₀)) htj hF hFb
  refine ⟨g, hg, hgb, fun γ hγ ↦ ?_⟩
  have hyk : Tendsto (fun i ↦ y γ (k i + j₀)) atTop (𝓝 γ) :=
    (hyt γ).comp ((tendsto_add_atTop_nat j₀).comp hk.tendsto_atTop)
  have h1 := hgt.tendsto_comp hg.continuous.continuousAt hyk
  have h2 := (tendstoLocallyUniformly_subseq htj hk.tendsto_atTop).tendsto_comp
    hψ.continuous.continuousAt hyk
  have h3 : Tendsto (fun i ↦ b γ * (Real.exp (ψs (k i + j₀) (y γ (k i + j₀)) - ψ γ) : ℂ))
      atTop (𝓝 (b γ * (Real.exp (ψ γ - ψ γ) : ℂ))) :=
    Tendsto.const_mul _ ((continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp
      (h2.sub_const _))
  rw [sub_self, Real.exp_zero, ofReal_one, mul_one] at h3
  exact tendsto_nhds_unique h1 (h3.congr fun i ↦ (hFa (k i) γ hγ).symm)

/-- **Proposition 5.2.** -/
theorem IsWeakLimit.isInterpolatingSeq {φ ψ : Cn n → ℝ} (hφ : IsWeight m M φ)
    {Λ Γ : Set (Cn n)} (hlim : IsWeakLimit φ Λ ψ Γ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : IsInterpolatingSeq φ p Λ) : IsInterpolatingSeq ψ p Γ := by
  obtain ⟨ζ, H, hH, ht, hconv⟩ := hlim
  set ψs : ℕ → Cn n → ℝ := fun j z ↦ φ (z - ζ j) + (H j z).re
  have hψw : ∀ j, IsWeight m M (ψs j) := fun j ↦ IsWeight_translate hφ (ζ j) (hH j)
  have hψ : IsWeight m M ψ := isWeight_of_tendsto hψw ht
  have h' : IsInterpolatingSeq φ ∞ Λ := isInterpolatingSeq_of_isInterpolatingSeq hφ hp le_top h
  refine isInterpolatingSeq_of_isInterpolatingSeq hψ le_top hp ?_
  obtain ⟨δ, hδ, hsep⟩ := isSeparated_of_isInterpolatingSeq hφ le_top h'
  have hsepj : ∀ j, ∀ a ∈ (fun a ↦ a + ζ j) '' Λ, ∀ b ∈ (fun a ↦ a + ζ j) '' Λ, a ≠ b →
      δ ≤ dist a b := by
    rintro j _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [dist_add_right]
    exact hsep a ha b hb fun h ↦ hab (by rw [h])
  have hΓsep : IsSeparated Γ := ⟨δ, hδ, hconv.le_dist hsepj⟩
  obtain ⟨C, hC⟩ := exists_interpolation_constant hφ le_top h'
  intro b hb
  set S : ℝ := (seqNorm ψ ∞ Γ b).toReal
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have hS : ∀ γ ∈ Γ, ‖b γ‖ * Real.exp (-ψ γ) ≤ S := fun γ hγ ↦ by
    refine (ENNReal.ofReal_le_iff_le_toReal hb.ne).1 ?_
    rw [seqNorm, ite_eq_left rfl]
    exact le_iSup₂ (f := fun s (_ : s ∈ Γ) ↦ ENNReal.ofReal (‖b s‖ * Real.exp (-ψ s))) γ hγ
  -- interpolation with a uniform constant for the translated weights
  have hsolve : ∀ j, ∀ a : Cn n → ℂ,
      (∀ x ∈ (fun a ↦ a + ζ j) '' Λ, ‖a x‖ * Real.exp (-ψs j x) ≤ S) →
      ∃ F : Cn n → ℂ, Differentiable ℂ F ∧ (∀ z, ‖F z‖ * Real.exp (-ψs j z) ≤ C * S) ∧
        ∀ x ∈ (fun a ↦ a + ζ j) '' Λ, F x = a x := fun j a ha ↦
    exists_interpolant_translate hC (ζ j) (hH j) hS0 ha
  -- the points near the points of the limit set
  have hch : ∀ γ : Γ, ∃ y : ℕ → Cn n, (∀ᶠ j in atTop, y j ∈ (fun a ↦ a + ζ j) '' Λ) ∧
      Tendsto y atTop (𝓝 γ) := fun γ ↦ hconv.exists_tendsto γ.property
  choose y hy hyt using hch
  -- interpolation on finite subsets of the limit set
  have hfinite := exists_interpolant_finset hψw hψ ht hy hyt hS0 hS hsolve
  -- exhaustion of the limit set
  have hT : ∀ i : ℕ, ∃ T : Finset Γ, ∀ γ : Γ, γ ∈ T ↔ ‖(γ : Cn n)‖ ≤ i := by
    intro i
    obtain ⟨N, hN⟩ := hΓsep.isRelativelySeparated.exists_encard_inter_closedBall_le i
    have h1 : (Γ ∩ closedBall 0 i).Finite := finite_of_encard_le_coe (hN 0)
    have h2 : {γ : Γ | ‖(γ : Cn n)‖ ≤ i}.Finite := by
      refine (h1.preimage Subtype.val_injective.injOn).subset fun γ hγ ↦ ?_
      exact ⟨γ.property, mem_closedBall_zero_iff.2 hγ⟩
    exact ⟨h2.toFinset, fun γ ↦ h2.mem_toFinset⟩
  choose T hT using hT
  choose g hg hgb hgv using fun i ↦ hfinite (T i)
  have hconst : TendstoLocallyUniformly (fun _ : ℕ ↦ ψ) ψ atTop := fun u hu x ↦
    ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hu⟩
  obtain ⟨k, G, hk, hG, hGb, hGt⟩ := exists_subseq_memFock (fun _ ↦ hψ) hconst hg hgb
  refine ⟨G, (memFock_top_of_le hG hGb).1, fun γ hγ ↦ ?_⟩
  have h1 := (tendstoLocallyUniformlyOn_univ.2 hGt).tendsto_at (mem_univ γ)
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  obtain ⟨i₀, hi₀⟩ := exists_nat_ge ‖γ‖
  filter_upwards [hk.tendsto_atTop.eventually_ge_atTop i₀] with i hi
  exact (hgv (k i) ⟨γ, hγ⟩ ((hT _ _).2 (hi₀.trans (by exact_mod_cast hi)))).symm

/-- A joint limit of translates, with a change of gauge: some subsequence of the weights
`φ_j(z + x_j) - Re G_j(z)` converges to a weight, and the sets `Λ_j - x_j` converge weakly. -/
private theorem exists_joint_limit {φ : ℕ → Cn n → ℝ} (hφ : ∀ j, IsWeight m M (φ j))
    (x : ℕ → Cn n) (Λ : ℕ → Set (Cn n)) :
    ∃ (k : ℕ → ℕ) (G : ℕ → Cn n → ℂ) (ψ : Cn n → ℝ) (Γ : Set (Cn n)), StrictMono k ∧
      (∀ j, Differentiable ℂ (G j)) ∧ IsWeight m M ψ ∧
      TendstoLocallyUniformly (fun j z ↦ φ (k j) (z + x (k j)) - (G j z).re) ψ atTop ∧
      IsClosed Γ ∧ WeakConv (fun j ↦ (fun b ↦ b - x (k j)) '' Λ (k j)) Γ := by
  obtain ⟨Cg, hCg⟩ := exists_global_gauge n M
  choose G hG hGb using fun j ↦ hCg m (φ j) (hφ j) (x j)
  obtain ⟨k₁, ψ, hk₁, hψ, ht⟩ := exists_subseq_weight (φ := fun j z ↦ φ j (z + x j))
    (fun j ↦ isWeight_comp_add (hφ j) (x j)) (H := G) hG (C := Cg) fun j R z hz ↦ by
      rw [add_comm]
      exact hGb j R z hz
  obtain ⟨k₂, Γ, hk₂, hΓc, hconv⟩ :=
    exists_subseq_weakConv fun j ↦ (fun b ↦ b - x (k₁ j)) '' Λ (k₁ j)
  exact ⟨fun j ↦ k₁ (k₂ j), fun j ↦ G (k₁ (k₂ j)), ψ, Γ, hk₁.comp hk₂, fun j ↦ hG _, hψ,
    tendstoLocallyUniformly_subseq ht hk₂.tendsto_atTop, hΓc, hconv⟩

/-- If `Λ` is not a sampling set for `A^∞_φ`, there is a function of norm at most one that is at
least `1/2` somewhere and arbitrarily small on `Λ`. -/
private theorem exists_almost_vanishing {φ : Cn n → ℝ} {Λ : Set (Cn n)}
    (h : ¬ IsSamplingSeq φ ∞ Λ) (j : ℕ) : ∃ (g : Cn n → ℂ) (x : Cn n), Differentiable ℂ g ∧
      (∀ z, ‖g z‖ * Real.exp (-φ z) ≤ 1) ∧ 1 / 2 ≤ ‖g x‖ * Real.exp (-φ x) ∧
      ∀ a ∈ Λ, ‖g a‖ * Real.exp (-φ a) ≤ 1 / (j + 1) := by
  have h1 : ¬ ∀ F : Cn n → ℂ, MemFock φ ∞ F →
      fockNorm φ ∞ F ≤ ((j + 1 : ℕ) : ℝ≥0) * seqNorm φ ∞ Λ F ∧
        seqNorm φ ∞ Λ F ≤ ((j + 1 : ℕ) : ℝ≥0) * fockNorm φ ∞ F :=
    fun hc ↦ h ⟨_, hc⟩
  rw [not_forall] at h1
  obtain ⟨f, h2⟩ := h1
  rw [Classical.not_imp] at h2
  obtain ⟨hf, h3⟩ := h2
  have hJ : (1 : ℝ≥0∞) ≤ (((j + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast Nat.le_add_left 1 j
  have hle : seqNorm φ ∞ Λ f ≤ fockNorm φ ∞ f := by
    rw [seqNorm, fockNorm, ite_eq_left rfl, ite_eq_left rfl]
    exact iSup₂_le fun a _ ↦ le_iSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) a
  have hlt : (((j + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) * seqNorm φ ∞ Λ f < fockNorm φ ∞ f := by
    rw [← not_le]
    exact fun h4 ↦ h3 ⟨h4, hle.trans (le_mul_of_one_le_left zero_le hJ)⟩
  set S : ℝ := (fockNorm φ ∞ f).toReal
  have hSeq : fockNorm φ ∞ f = ENNReal.ofReal S := (ENNReal.ofReal_toReal hf.2.ne).symm
  have hS0 : 0 < S := ENNReal.toReal_pos (zero_le.trans_lt hlt).ne' hf.2.ne
  have hfS : ∀ z, ‖f z‖ * Real.exp (-φ z) ≤ S := fun z ↦ by
    refine (ENNReal.ofReal_le_iff_le_toReal hf.2.ne).1 ?_
    rw [fockNorm, ite_eq_left rfl]
    exact le_iSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) z
  obtain ⟨x, hx⟩ : ∃ x, S / 2 < ‖f x‖ * Real.exp (-φ x) := by
    have h4 : ENNReal.ofReal (S / 2) < fockNorm φ ∞ f := by
      rw [hSeq]
      exact (ENNReal.ofReal_lt_ofReal_iff hS0).2 (half_lt_self hS0)
    rw [fockNorm, ite_eq_left rfl] at h4
    obtain ⟨x, hx⟩ := lt_iSup_iff.1 h4
    exact ⟨x, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hx⟩
  have hsmall : ∀ a ∈ Λ, ‖f a‖ * Real.exp (-φ a) ≤ S / (j + 1) := by
    intro a ha
    have h4 : ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ≤ seqNorm φ ∞ Λ f := by
      rw [seqNorm, ite_eq_left rfl]
      exact le_iSup₂ (f := fun s (_ : s ∈ Λ) ↦
        ENNReal.ofReal (‖f s‖ * Real.exp (-φ s))) a ha
    have h5 := (mul_le_mul' le_rfl h4).trans_lt hlt
    rw [hSeq, ENNReal.coe_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_ofReal_iff hS0,
      Nat.cast_add_one] at h5
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact h5.le
  have e : ∀ z, ‖(S⁻¹ : ℂ) * f z‖ * Real.exp (-φ z) =
      S⁻¹ * (‖f z‖ * Real.exp (-φ z)) := fun z ↦ by
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg hS0.le, mul_assoc]
  refine ⟨fun z ↦ (S⁻¹ : ℂ) * f z, x, hf.1.const_mul _, fun z ↦ ?_, ?_, fun a ha ↦ ?_⟩
  · rw [e, inv_mul_le_iff₀ hS0, mul_one]
    exact hfS z
  · rw [e, le_inv_mul_iff₀ hS0]
    linarith
  · rw [e, inv_mul_le_iff₀ hS0, mul_one_div]
    exact hsmall a ha

/-- The compactness argument for sampling (proofs of Theorems 5.3 and 1.4 (a)): if no `Λ_j` is a
sampling set for `A^∞_{φ_j}`, some joint limit of translates is not a uniqueness set. -/
theorem exists_limit_not_uniqueness {φ : ℕ → Cn n → ℝ} (hφ : ∀ j, IsWeight m M (φ j))
    {Λ : ℕ → Set (Cn n)} (h : ∀ j, ¬ IsSamplingSeq (φ j) ∞ (Λ j)) :
    ∃ (k : ℕ → ℕ) (ζ : ℕ → Cn n) (H : ℕ → Cn n → ℂ) (ψ : Cn n → ℝ) (Γ : Set (Cn n)),
      StrictMono k ∧ (∀ j, Differentiable ℂ (H j)) ∧ IsWeight m M ψ ∧
      TendstoLocallyUniformly (fun j z ↦ φ (k j) (z - ζ j) + (H j z).re) ψ atTop ∧
      WeakConv (fun j ↦ (fun a ↦ a + ζ j) '' Λ (k j)) Γ ∧ ¬ IsUniquenessSet ψ Γ := by
  choose g x hg hg1 hg2 hg3 using fun j ↦ exists_almost_vanishing (h j) j
  obtain ⟨K, G, ψ, Γ, hKm, hG, hψ, htG, -, hconv₀⟩ := exists_joint_limit hφ x Λ
  have hconv : WeakConv (fun j ↦ (fun a ↦ a + -x (K j)) '' Λ (K j)) Γ := by
    simpa only [← sub_eq_add_neg] using hconv₀
  set ψs : ℕ → Cn n → ℝ := fun j z ↦ φ (K j) (z - -x (K j)) + (-G j z).re with hψs
  have hψw : ∀ j, IsWeight m M (ψs j) := fun j ↦
    IsWeight_translate (hφ (K j)) (-x (K j)) (hG j).neg
  have htψ : TendstoLocallyUniformly ψs ψ atTop := by
    have h2 : ψs = fun j z ↦ φ (K j) (z + x (K j)) - (G j z).re := by
      funext j z
      rw [hψs]
      simp only [sub_neg_eq_add, neg_re, ← sub_eq_add_neg]
    rw [h2]
    exact htG
  -- the translated functions
  set F : ℕ → Cn n → ℂ := fun j z ↦ cexp (-G j z) * g (K j) (z - -x (K j)) with hF
  have hFd : ∀ j, Differentiable ℂ (F j) := fun j ↦
    (hG j).neg.cexp.mul ((hg (K j)).comp (differentiable_id.sub_const _))
  have e : ∀ j z, ‖F j z‖ * Real.exp (-ψs j z) =
      ‖g (K j) (z + x (K j))‖ * Real.exp (-φ (K j) (z + x (K j))) := fun j z ↦ by
    rw [hF, hψs]
    simp only [sub_neg_eq_add, neg_re]
    rw [norm_mul, Complex.norm_exp, neg_add, neg_neg, Real.exp_add, neg_re,
      Real.exp_neg (G j z).re]
    field_simp
  obtain ⟨k₃, f, hk₃, hf, hfb, hft⟩ := exists_subseq_memFock hψw htψ hFd (S := 1)
    fun j z ↦ (e j z).trans_le (hg1 _ _)
  have htψ₃ := tendstoLocallyUniformly_subseq htψ hk₃.tendsto_atTop
  have hlimf : ∀ (y : ℕ → Cn n) (a : Cn n), Tendsto y atTop (𝓝 a) →
      Tendsto (fun j ↦ ‖F (k₃ j) (y j)‖ * Real.exp (-ψs (k₃ j) (y j))) atTop
        (𝓝 (‖f a‖ * Real.exp (-ψ a))) := fun y a hy ↦
    (hft.tendsto_comp hf.continuous.continuousAt hy).norm.mul
      (Real.continuous_exp.continuousAt.tendsto.comp
        (htψ₃.tendsto_comp hψ.continuous.continuousAt hy).neg)
  refine ⟨fun j ↦ K (k₃ j), fun j ↦ -x (K (k₃ j)), fun j z ↦ -G (k₃ j) z, ψ, Γ,
    hKm.comp hk₃, fun j ↦ (hG _).neg, hψ, htψ₃, hconv.subseq hk₃, fun hu ↦ ?_⟩
  have h0 : ∀ a ∈ Γ, f a = 0 := by
    intro a ha
    obtain ⟨y, hy, hya⟩ := (hconv.subseq hk₃).exists_tendsto ha
    have h1 := hlimf y a hya
    have h2 : ‖f a‖ * Real.exp (-ψ a) ≤ 0 := by
      refine le_of_tendsto_of_tendsto h1 tendsto_one_div_add_atTop_nhds_zero_nat ?_
      filter_upwards [hy] with j ⟨b, hb, hby⟩
      rw [e, ← hby, neg_add_cancel_right]
      refine (hg3 _ b hb).trans (one_div_le_one_div_of_le (by positivity) ?_)
      have h3 : j ≤ K (k₃ j) := (hKm.comp hk₃).id_le j
      have h4 : (j : ℝ) ≤ (K (k₃ j) : ℝ) := by exact_mod_cast h3
      linarith
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left h2 (Real.exp_pos _))
  have hfz := hu f (memFock_top_of_le hf hfb).1 h0
  have h1 := hlimf (fun _ ↦ 0) 0 tendsto_const_nhds
  have h2 : 1 / 2 ≤ ‖f 0‖ * Real.exp (-ψ 0) := by
    refine ge_of_tendsto' h1 fun j ↦ ?_
    rw [e, zero_add]
    exact hg2 _
  rw [hfz] at h2
  simp only [Pi.zero_apply, norm_zero, zero_mul] at h2
  norm_num at h2

/-- **Theorem 5.3.** For `p < ∞` the set has to be relatively separated: `Λ = ℂⁿ`. -/
theorem isSamplingSeq_iff_forall_isWeakLimit {φ : Cn n → ℝ} (hφ : IsWeight m M φ)
    {Λ : Set (Cn n)} {p : ℝ≥0∞} (hp : 1 ≤ p) (hΛ : p ≠ ∞ → IsRelativelySeparated Λ) :
    IsSamplingSeq φ p Λ ↔ ∀ ψ Γ, IsWeakLimit φ Λ ψ Γ → IsUniquenessSet ψ Γ := by
  have htop : ∀ Λ : Set (Cn n), IsSamplingSeq φ ∞ Λ ↔
      ∀ ψ Γ, IsWeakLimit φ Λ ψ Γ → IsUniquenessSet ψ Γ := by
    refine fun Λ ↦ ⟨fun h ψ Γ hlim ↦ isUniquenessSet_of_isSamplingSeq
      (hlim.isSamplingSeq hφ le_top h), fun h ↦ ?_⟩
    by_contra hcon
    obtain ⟨k, ζ, H, ψ, Γ, -, hH, -, ht, hconv, hnu⟩ :=
      exists_limit_not_uniqueness (φ := fun _ ↦ φ) (fun _ ↦ hφ) (Λ := fun _ ↦ Λ) fun _ ↦ hcon
    exact hnu (h ψ Γ ⟨ζ, H, hH, ht, hconv⟩)
  rcases eq_or_ne p ∞ with rfl | hp'
  · exact htop Λ
  refine ⟨fun h ↦ (htop Λ).1
    (isSamplingSeq_of_isSamplingSeq hφ hp le_top (fun h ↦ absurd h hp') h), fun h ↦ ?_⟩
  exact isSamplingSeq_of_isSamplingSeq hφ le_top hp (fun _ ↦ hΛ hp') ((htop Λ).2 h)

/-- A sequence of supremum norm one has a term of size at least `1/2`. -/
private theorem exists_half_le_norm {ι : Type*} {c : ι → ℂ} (hc : lpNorm ∞ c = 1) :
    ∃ x, 1 / 2 ≤ ‖c x‖ := by
  have h1 : (2⁻¹ : ℝ≥0∞) < ⨆ x, ‖c x‖ₑ := by
    rw [lpNorm, ite_eq_left rfl] at hc
    rw [hc]
    exact ENNReal.inv_lt_one.2 (by norm_num)
  obtain ⟨x, hx⟩ := lt_iSup_iff.1 h1
  refine ⟨x, ?_⟩
  rw [← ofReal_norm, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]] at hx
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).1 hx).le

/-- The terms of a sequence of supremum norm one are bounded by one. -/
private theorem norm_le_one_of_lpNorm_eq_one {ι : Type*} {c : ι → ℂ} (hc : lpNorm ∞ c = 1)
    (x : ι) : ‖c x‖ ≤ 1 := by
  rw [lpNorm, ite_eq_left rfl] at hc
  have h : ‖c x‖ₑ ≤ 1 := hc ▸ le_iSup (fun x ↦ ‖c x‖ₑ) x
  rwa [← ofReal_norm, ENNReal.ofReal_le_one] at h

/-- Diagonal extraction of the coefficients: the coefficient at the point of the `j`-th set that
tends to `γ` converges along a subsequence. -/
private theorem exists_subseq_coeff {X Γ : Type*} [Countable Γ] {J : ℕ → Type*}
    (q : ∀ j, J j → X) (hqi : ∀ j, Function.Injective (q j)) (y : Γ → ℕ → X) (d : ∀ j, J j → ℂ)
    (hd : ∀ j b, ‖d j b‖ ≤ 1) :
    ∃ (D : ℕ → Γ → ℂ) (c : Γ → ℂ) (χ : ℕ → ℕ), StrictMono χ ∧
      (∀ j γ b, q j b = y γ j → D j γ = d j b) ∧ (∀ γ, ‖c γ‖ ≤ 1) ∧
      Tendsto (fun j ↦ D (χ j)) atTop (𝓝 c) := by
  classical
  set D : ℕ → Γ → ℂ := fun j γ ↦ if h : ∃ b, q j b = y γ j then d j h.choose else 0 with hD
  have hDd : ∀ j γ b, q j b = y γ j → D j γ = d j b := by
    intro j γ b hb
    have h : ∃ b, q j b = y γ j := ⟨b, hb⟩
    simp only [hD, dite_eq_left h]
    rw [hqi j (h.choose_spec.trans hb.symm)]
  have hD1 : ∀ j, D j ∈ univ.pi fun _ : Γ ↦ closedBall (0 : ℂ) 1 := by
    intro j γ _
    rw [mem_closedBall_zero_iff]
    simp only [hD]
    split_ifs
    · exact hd _ _
    · simp
  obtain ⟨c, hc, χ, hχ, hDt⟩ :=
    (isCompact_univ_pi fun _ : Γ ↦ isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hD1
  exact ⟨D, c, χ, hχ, hDd, fun γ ↦ mem_closedBall_zero_iff.1 (hc γ (mem_univ _)), hDt⟩

/-- Convergence of the sums of normalized kernels over weakly convergent sets, with convergent
weights, points and coefficients. -/
private theorem tendsto_tsum_mul_normKernel {ψs : ℕ → Cn n → ℝ} {ψ : Cn n → ℝ}
    (hψw : ∀ j, IsWeight m M (ψs j)) (hψ : IsWeight m M ψ)
    (ht : TendstoLocallyUniformly ψs ψ atTop) {J : ℕ → Type} (q : ∀ j, J j → Cn n)
    (hqi : ∀ j, Function.Injective (q j)) {δ : ℝ} (hδ : 0 < δ)
    (hqsep : ∀ j a b, a ≠ b → δ ≤ dist (q j a) (q j b)) {Γ : Set (Cn n)}
    (hΓ : WeakConv (fun j ↦ range (q j)) Γ) (hΓsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b)
    (y : Γ → ℕ → Cn n) (hy : ∀ γ, ∀ᶠ j in atTop, y γ j ∈ range (q j))
    (hyt : ∀ γ : Γ, Tendsto (y γ) atTop (𝓝 γ)) (d : ∀ j, J j → ℂ) (hd : ∀ j b, ‖d j b‖ ≤ 1)
    (D : ℕ → Γ → ℂ) (hDd : ∀ j γ b, q j b = y γ j → D j γ = d j b) {c : Γ → ℂ}
    (hDt : ∀ γ, Tendsto (fun j ↦ D j γ) atTop (𝓝 (c γ))) {z : ℕ → Cn n} {z₀ : Cn n}
    (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun j ↦ ∑' b, d j b * normKernel (ψs j) (z j) (q j b)) atTop
      (𝓝 (∑' γ : Γ, c γ * normKernel ψ z₀ γ)) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hbd⟩ := exists_normKernel_bounds n (hψw 0).pos M
  refine tendsto_tsum_of_weakConv q hqi hδ hqsep hΓ hΓsep y hy hyt
    (g := fun γ j ↦ D j γ * normKernel (ψs j) (z j) (y γ j))
    (C := C₀ * Real.exp c₀) (c := c₀) hc₀ z₀ ?_ (fun γ ↦ ?_) (fun γ ↦ ?_)
  · filter_upwards [Metric.tendsto_nhds.1 hz 1 one_pos] with j hj b
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hd _ _)).trans
      (((hbd _ (hψw _)).2 _ _).trans ?_)
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₀.le
    have h1 := norm_sub_le_norm_sub_add_norm_sub z₀ (z j) (q j b)
    have h2 : ‖z₀ - z j‖ ≤ 1 := by
      rw [← dist_eq_norm, dist_comm]
      exact hj.le
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 le_rfl)) hc₀.le
    linarith
  · exact Eventually.of_forall fun j b hb ↦ by rw [hDd _ _ _ hb, hb]
  · refine (hDt γ).mul ?_
    have hKt := (tendsto_fockKernel hψw ht).tendsto_comp
      (continuous_fockKernel hψ).continuousAt (hz.prodMk_nhds (hyt γ))
    have hz' := ht.tendsto_comp hψ.continuous.continuousAt hz
    have hw' := ht.tendsto_comp hψ.continuous.continuousAt (hyt γ)
    exact hKt.mul ((continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp
      (hz'.neg.sub hw'))

/-- The absolute value of a sum of normalized kernels after a translation and a change of gauge:
the coefficients are multiplied by unimodular factors. -/
private theorem norm_tsum_normKernel_comp_add {φ : Cn n → ℝ} (hφ : IsWeight m M φ) (a : Cn n)
    {H : Cn n → ℂ} (hH : Differentiable ℂ H) {J : Type*} (c : J → ℂ) (p : J → Cn n) (z : Cn n) :
    ‖∑' b, c b * normKernel φ (z + a) (p b)‖ =
      ‖∑' b, c b * cexp (I * (H (p b - a)).im) *
        normKernel (fun x ↦ φ (x + a) + (H x).re) z (p b - a)‖ := by
  have h1 : ∀ b, c b * normKernel φ (z + a) (p b) =
      conj (cexp (I * (H z).im)) * (c b * cexp (I * (H (p b - a)).im) *
        normKernel (fun x ↦ φ (x + a) + (H x).re) z (p b - a)) := by
    intro b
    have h2 := normKernel_comp_add hφ a hH z (p b - a)
    rw [sub_add_cancel] at h2
    rw [h2]
    ring
  rw [tsum_congr h1, tsum_mul_left, norm_mul, RCLike.norm_conj,
    show ‖cexp (I * (H z).im)‖ = 1 from norm_exp_I_mul_ofReal _, one_mul]

/-- Points of the weakly convergent sets that tend to the points of the limit set, chosen to be `0`
at the point `0`, which belongs to all the sets. -/
private theorem exists_points_of_weakConv {S : ℕ → Set (Cn n)} {Γ : Set (Cn n)}
    (h : WeakConv S Γ) (h0 : ∀ j, (0 : Cn n) ∈ S j) :
    ∃ y : Γ → ℕ → Cn n, (∀ γ, ∀ᶠ j in atTop, y γ j ∈ S j) ∧
      (∀ γ : Γ, Tendsto (y γ) atTop (𝓝 γ)) ∧ ∀ γ : Γ, (γ : Cn n) = 0 → ∀ j, y γ j = 0 := by
  have hch : ∀ γ : Γ, ∃ y : ℕ → Cn n, (∀ᶠ j in atTop, y j ∈ S j) ∧
      Tendsto y atTop (𝓝 γ) ∧ ((γ : Cn n) = 0 → ∀ j, y j = 0) := by
    intro γ
    by_cases hγ : (γ : Cn n) = 0
    · refine ⟨fun _ ↦ 0, Eventually.of_forall h0, ?_, fun _ _ ↦ rfl⟩
      rw [hγ]
      exact tendsto_const_nhds
    · obtain ⟨y, hy, hyt⟩ := h.exists_tendsto γ.property
      exact ⟨y, hy, hyt, fun h ↦ absurd h hγ⟩
  choose y hy hyt hy0 using hch
  exact ⟨y, hy, hyt, hy0⟩

/-- The compactness argument for interpolation (**Lemma 5.4**), for a sequence of weights. If the
sums `∑ c_λ e^{-φ_j(λ)} K_{φ_j,λ}`, `‖c‖_∞ = 1`, tend to `0` on `Λ_j`, then a joint limit `(Γ, ψ)`
of translates has a bounded sequence `c ≠ 0` such that `∑ c_γ e^{-ψ(γ)} K_{ψ,γ}` vanishes on `Γ`;
if they tend to `0` everywhere, the limit sum vanishes everywhere. -/
theorem exists_limit_dependent {φ : ℕ → Cn n → ℝ} (hφ : ∀ j, IsWeight m M (φ j))
    {Λ : ℕ → Set (Cn n)} {δ : ℝ} (hδ : 0 < δ)
    (hΛ : ∀ j, ∀ a ∈ Λ j, ∀ b ∈ Λ j, a ≠ b → δ ≤ dist a b) {c : ∀ j, Λ j → ℂ}
    (hc : ∀ j, lpNorm ∞ (c j) = 1) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ j, ∀ z ∈ Λ j, ‖∑' a : Λ j, c j a * normKernel (φ j) z a‖ ≤ ε j) :
    ∃ (k : ℕ → ℕ) (a : ℕ → Cn n) (H : ℕ → Cn n → ℂ) (ψ : Cn n → ℝ) (Γ : Set (Cn n))
      (c' : Γ → ℂ), StrictMono k ∧ (∀ j, a j ∈ Λ (k j)) ∧ (∀ j, Differentiable ℂ (H j)) ∧
      IsWeight m M ψ ∧
      TendstoLocallyUniformly (fun j z ↦ φ (k j) (z + a j) + (H j z).re) ψ atTop ∧
      WeakConv (fun j ↦ (fun b ↦ b - a j) '' Λ (k j)) Γ ∧ IsSeparated Γ ∧
      lpNorm ∞ c' < ∞ ∧ c' ≠ 0 ∧ (∀ z ∈ Γ, ∑' b : Γ, c' b * normKernel ψ z b = 0) ∧
      ((∀ j z, ‖∑' b : Λ j, c j b * normKernel (φ j) z b‖ ≤ ε j) →
        ∀ z, ∑' b : Γ, c' b * normKernel ψ z b = 0) := by
  choose x hx using fun j ↦ exists_half_le_norm (hc j)
  have hc1 : ∀ j y, ‖c j y‖ ≤ 1 := fun j ↦ norm_le_one_of_lpNorm_eq_one (hc j)
  obtain ⟨k, G, ψ, Γ, hkm, hG, hψ, htG, hΓc, hconv⟩ :=
    exists_joint_limit hφ (fun j ↦ (x j : Cn n)) Λ
  set a : ℕ → Cn n := fun j ↦ (x (k j) : Cn n) with ha
  set H : ℕ → Cn n → ℂ := fun j z ↦ -G j z with hH
  have hHd : ∀ j, Differentiable ℂ (H j) := fun j ↦ (hG j).neg
  set ψs : ℕ → Cn n → ℝ := fun j z ↦ φ (k j) (z + a j) + (H j z).re with hψs
  have hψeq : ∀ j, ψs j = fun z ↦ φ (k j) (z - -a j) + (H j z).re := fun j ↦ by
    simp only [hψs, sub_neg_eq_add]
  have hψw : ∀ j, IsWeight m M (ψs j) := fun j ↦
    hψeq j ▸ IsWeight_translate (hφ (k j)) (-a j) (hHd j)
  have htψ : TendstoLocallyUniformly ψs ψ atTop := by
    have h2 : ψs = fun j z ↦ φ (k j) (z + x (k j)) - (G j z).re := by
      funext j z
      simp only [hψs, hH, ha, neg_re, ← sub_eq_add_neg]
    rw [h2]
    exact htG
  -- the unimodular factors of the kernels
  set u : ℕ → Cn n → ℂ := fun j z ↦ cexp (I * (H j z).im)
  have hu1 : ∀ j z, ‖u j z‖ = 1 := fun j z ↦ norm_exp_I_mul_ofReal _
  -- the translated sets and sequences
  set q : ∀ j, Λ (k j) → Cn n := fun j b ↦ (b : Cn n) - a j with hq
  have hqi : ∀ j, Function.Injective (q j) := fun j b b' h ↦
    Subtype.ext (sub_left_injective h)
  have hqsep : ∀ j b b', b ≠ b' → δ ≤ dist (q j b) (q j b') := fun j b b' hne ↦ by
    simp only [hq, dist_sub_right]
    exact hΛ (k j) b b.property b' b'.property fun h ↦ hne (Subtype.ext h)
  have hrange : ∀ j, range (q j) = (fun b ↦ b - a j) '' Λ (k j) := fun j ↦
    (image_eq_range (fun b ↦ b - a j) (Λ (k j))).symm
  have hconvq : WeakConv (fun j ↦ range (q j)) Γ := by
    simp only [hrange]
    exact hconv
  have hΓsep : ∀ b ∈ Γ, ∀ b' ∈ Γ, b ≠ b' → δ ≤ dist b b' := by
    refine hconvq.le_dist fun j ↦ ?_
    rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ hne
    exact hqsep j b b' fun h ↦ hne (by rw [h])
  have hΓ : IsSeparated Γ := ⟨δ, hδ, hΓsep⟩
  have h0mem : ∀ j, ∃ b : Λ (k j), q j b = 0 := fun j ↦ ⟨x (k j), sub_self _⟩
  have h0Γ : (0 : Cn n) ∈ Γ := by
    rw [← hΓc.closure_eq]
    exact hconvq.mem_closure (x := fun _ ↦ 0)
      (Eventually.of_forall fun j ↦ h0mem j).frequently tendsto_const_nhds
  have : Countable Γ := by
    obtain ⟨N, hN⟩ := isRelativelySeparated_iff.1 hΓ.isRelativelySeparated
    exact hN.countable
  set d : ∀ j, Λ (k j) → ℂ := fun j b ↦ c (k j) b * u j (q j b) with hd
  have hd1 : ∀ j b, ‖d j b‖ ≤ 1 := fun j b ↦ by
    rw [hd, norm_mul, hu1, mul_one]
    exact hc1 _ _
  obtain ⟨y, hy, hyt, hy0⟩ := exists_points_of_weakConv hconvq fun j ↦ h0mem j
  obtain ⟨D, c', χ, hχ, hDd, hc'1, hDt⟩ := exists_subseq_coeff q hqi y d hd1
  -- convergence of the sums
  have htψχ := tendstoLocallyUniformly_subseq htψ hχ.tendsto_atTop
  have hsum : ∀ (z : ℕ → Cn n) (z₀ : Cn n), Tendsto z atTop (𝓝 z₀) →
      Tendsto (fun j ↦ ∑' b, d (χ j) b * normKernel (ψs (χ j)) (z j) (q (χ j) b)) atTop
        (𝓝 (∑' γ : Γ, c' γ * normKernel ψ z₀ γ)) := fun z z₀ hz ↦
    tendsto_tsum_mul_normKernel (fun j ↦ hψw (χ j)) hψ htψχ (fun j ↦ q (χ j)) (fun j ↦ hqi _)
      hδ (fun j ↦ hqsep _) (hconvq.subseq hχ) hΓsep (fun γ j ↦ y γ (χ j))
      (fun γ ↦ hχ.tendsto_atTop.eventually (hy γ)) (fun γ ↦ (hyt γ).comp hχ.tendsto_atTop)
      (fun j ↦ d (χ j)) (fun j ↦ hd1 _) (fun j ↦ D (χ j)) (fun j ↦ hDd _)
      (fun γ ↦ (tendsto_pi_nhds.1 hDt) γ) hz
  have hnorm : ∀ j z, ‖∑' b : Λ (k j), c (k j) b * normKernel (φ (k j)) (z + a j) b‖ =
      ‖∑' b, d j b * normKernel (ψs j) z (q j b)‖ := fun j z ↦
    norm_tsum_normKernel_comp_add (hφ (k j)) (a j) (hHd j) (c (k j)) (fun b ↦ (b : Cn n)) z
  have hεt : Tendsto (fun j ↦ ε (k (χ j))) atTop (𝓝 0) :=
    hε.comp (hkm.comp hχ).tendsto_atTop
  have hzero : ∀ (z : ℕ → Cn n) (z₀ : Cn n), Tendsto z atTop (𝓝 z₀) →
      (∀ᶠ j in atTop, ‖∑' b : Λ (k (χ j)),
        c (k (χ j)) b * normKernel (φ (k (χ j))) (z j + a (χ j)) b‖ ≤ ε (k (χ j))) →
      ∑' γ : Γ, c' γ * normKernel ψ z₀ γ = 0 := by
    intro z z₀ hz hle
    refine tendsto_nhds_unique (hsum z z₀ hz) (squeeze_zero_norm' ?_ hεt)
    filter_upwards [hle] with j hj
    rwa [hnorm] at hj
  have hc'0 : 1 / 2 ≤ ‖c' ⟨0, h0Γ⟩‖ := by
    refine ge_of_tendsto' ((tendsto_pi_nhds.1 hDt) ⟨0, h0Γ⟩).norm fun j ↦ ?_
    have h1 : q (χ j) (x (k (χ j))) = y ⟨0, h0Γ⟩ (χ j) := by
      rw [hy0 ⟨0, h0Γ⟩ rfl]
      exact sub_self _
    rw [hDd _ _ _ h1, hd, norm_mul, hu1, mul_one]
    exact hx _
  refine ⟨fun j ↦ k (χ j), fun j ↦ a (χ j), fun j ↦ H (χ j), ψ, Γ, c', hkm.comp hχ,
    fun j ↦ (x _).property, fun j ↦ hHd _, hψ, htψχ, hconv.subseq hχ, hΓ, ?_, ?_, ?_, ?_⟩
  · rw [lpNorm, ite_eq_left rfl]
    refine lt_of_le_of_lt (iSup_le fun γ ↦ ?_) ENNReal.one_lt_top
    rw [← ofReal_norm, ENNReal.ofReal_le_one]
    exact hc'1 γ
  · intro h0
    rw [h0, Pi.zero_apply, norm_zero] at hc'0
    norm_num at hc'0
  · intro z hz
    refine hzero (fun j ↦ y ⟨z, hz⟩ (χ j)) z ((hyt ⟨z, hz⟩).comp hχ.tendsto_atTop) ?_
    filter_upwards [hχ.tendsto_atTop.eventually (hy ⟨z, hz⟩)] with j ⟨b, hb⟩
    refine h _ _ ?_
    rw [← hb, show q (χ j) b + a (χ j) = b from sub_add_cancel _ _]
    exact b.property
  · intro hall z
    exact hzero (fun _ ↦ z) z tendsto_const_nhds (Eventually.of_forall fun j ↦ hall _ _)

/-- For an interpolating set the kernels are independent over the bounded sequences, already on the
set itself. -/
theorem eq_zero_of_isInterpolatingSeq {ψ : Cn n → ℝ} (hψ : IsWeight m M ψ) {Γ : Set (Cn n)}
    (h : IsInterpolatingSeq ψ ∞ Γ) {c : Γ → ℂ} (hc : lpNorm ∞ c < ∞)
    (h0 : ∀ z ∈ Γ, ∑' b : Γ, c b * normKernel ψ z b = 0) : c = 0 := by
  obtain ⟨W, B, hW, hB, hBG, -⟩ := exists_gram_inverse_of_isInterpolatingSeq hψ h
  have hΓ : IsRelativelySeparated Γ :=
    (isSeparated_of_isInterpolatingSeq hψ le_top h).isRelativelySeparated
  obtain ⟨N, hN⟩ := isRelativelySeparated_iff.1 hΓ
  obtain ⟨c₀, C, hc₀, -, hker⟩ := exists_normKernel_bounds n hψ.pos M
  obtain ⟨E, hE⟩ := exists_tsum_exp_le n N C hc₀
  obtain ⟨C₁, hC₁⟩ := exists_tsum_le (Cn n)
  funext a
  classical
  set S : ℝ≥0∞ := lpNorm ∞ c with hS
  have hcS : ∀ x, ‖c x‖ₑ ≤ S := fun x ↦ by
    rw [hS, lpNorm, ite_eq_left rfl]
    exact le_iSup (fun x ↦ ‖c x‖ₑ) x
  -- the double series converges absolutely
  set F : Γ → Γ → ℂ := fun y x ↦ B a y * (normKernel ψ y x * c x) with hF
  have hFsum : Summable (Function.uncurry F) := by
    refine Summable.of_eNorm (ne_top_of_le_ne_top
      (b := (C₁ * N * amalgamNorm (fun u ↦ W (-u))) * (E * S)) ?_ ?_)
    · rw [amalgamNorm_comp_neg]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.natCast_ne_top N)) hW.ne) (ENNReal.mul_ne_top ENNReal.coe_ne_top hc.ne)
    rw [tsum_prod']
    have h1 : ∀ y : Γ, ∑' x : Γ, ‖Function.uncurry F (y, x)‖ₑ ≤
        W (-((y : Cn n) - a)) * (E * S) := by
      intro y
      have h2 : ∀ x : Γ, ‖Function.uncurry F (y, x)‖ₑ ≤ W (-((y : Cn n) - a)) *
          (ENNReal.ofReal (C * Real.exp (-c₀ * ‖(y : Cn n) - x‖)) * S) := by
        intro x
        simp only [Function.uncurry_apply_pair, hF, eNorm_mul]
        refine mul_le_mul' ?_ (mul_le_mul' ?_ (hcS x))
        · rw [neg_sub]
          exact hB a y
        · rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((hker ψ hψ).2 _ _)
      refine (tsum_le_tsum h2).trans ?_
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      exact mul_le_mul' le_rfl (mul_le_mul' (hE _ hN _) le_rfl)
    refine (tsum_le_tsum h1).trans ?_
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul' (hC₁ (fun u ↦ W (-u)) N _ hN (a : Cn n)) le_rfl
  have h1 : ∑' y, ∑' x, F y x = 0 := by
    have h2 : ∀ y : Γ, ∑' x, F y x = 0 := fun y ↦ by
      simp only [hF]
      rw [tsum_mul_left, tsum_congr fun x : Γ ↦ mul_comm (normKernel ψ y x) (c x), h0 y y.property,
        mul_zero]
    simp only [h2, tsum_zero]
  have h3 : ∑' x, ∑' y, F y x = c a := by
    have h4 : ∀ x : Γ, ∑' y, F y x = if a = x then c x else 0 := fun x ↦ by
      have h5 : ∀ y : Γ, F y x = B a y * normKernel ψ y x * c x := fun y ↦ by
        simp only [hF, mul_assoc]
      rw [tsum_congr h5, tsum_mul_right, hBG a x, ite_mul, one_mul, zero_mul]
    rw [tsum_congr h4, tsum_eq_single a fun x hx ↦ ite_eq_right (Ne.symm hx), ite_eq_left rfl]
  rw [Pi.zero_apply, ← h3, hFsum.tsum_comm, h1]

/-- By homogeneity a lower bound for the Gram matrix on the sequences of norm one is a lower
bound on all bounded sequences. -/
private theorem lpNorm_le_of_boundedBelow {φ : Cn n → ℝ} {Λ : Set (Cn n)} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ c : Λ → ℂ, lpNorm ∞ c = 1 → ∃ z ∈ Λ, ε ≤ ‖∑' a : Λ, c a * normKernel φ z a‖)
    (c : Λ → ℂ) (hc : lpNorm ∞ c < ∞) :
    lpNorm ∞ c ≤ (ε.toNNReal⁻¹ : ℝ≥0) *
      lpNorm ∞ (fun x : Λ ↦ ∑' y : Λ, normKernel φ x y * c y) := by
  set G : (Λ → ℂ) → Λ → ℂ := fun c x ↦ ∑' y : Λ, normKernel φ x y * c y
  change _ ≤ _ * lpNorm ∞ (G c)
  have hGc : ∀ (c : Λ → ℂ) (x : Λ), ∑' y : Λ, c y * normKernel φ x y = G c x := fun c x ↦
    tsum_congr fun y ↦ mul_comm _ _
  rcases eq_or_ne (lpNorm ∞ c) 0 with h0 | h0
  · rw [h0]
    exact zero_le
  set s : ℝ := (lpNorm ∞ c).toReal with hs
  have hs0 : 0 < s := ENNReal.toReal_pos h0 hc.ne
  have hsup : ∀ d : Λ → ℂ, lpNorm ∞ d = ⨆ i, ‖d i‖ₑ := fun d ↦ by
    rw [lpNorm, ite_eq_left rfl]
  set d : Λ → ℂ := fun x ↦ (s⁻¹ : ℂ) * c x with hd
  have hd1 : lpNorm ∞ d = 1 := by
    have h1 : ‖(s⁻¹ : ℂ)‖ₑ = (lpNorm ∞ c)⁻¹ := by
      rw [← ofReal_norm, norm_inv, Complex.norm_of_nonneg hs0.le, ENNReal.ofReal_inv_of_pos hs0,
        hs, ENNReal.ofReal_toReal hc.ne]
    rw [hsup d]
    simp only [hd, eNorm_mul]
    rw [← ENNReal.mul_iSup, h1, ← hsup c, ENNReal.inv_mul_cancel h0 hc.ne]
  obtain ⟨z, hz, hle⟩ := h d hd1
  have h2 : ∑' a : Λ, d a * normKernel φ z a = (s⁻¹ : ℂ) * G c ⟨z, hz⟩ := by
    rw [← hGc c ⟨z, hz⟩, ← tsum_mul_left]
    exact tsum_congr fun a ↦ by rw [hd, mul_assoc]
  rw [h2, norm_mul, norm_inv, Complex.norm_of_nonneg hs0.le, le_inv_mul_iff₀ hs0] at hle
  have h3 : lpNorm ∞ c * ENNReal.ofReal ε ≤ lpNorm ∞ (G c) := by
    rw [← ENNReal.ofReal_toReal hc.ne, ← hs, ← ENNReal.ofReal_mul hs0.le, hsup (G c)]
    refine (ENNReal.ofReal_le_ofReal hle).trans ?_
    rw [ofReal_norm]
    exact le_iSup (fun x ↦ ‖G c x‖ₑ) ⟨z, hz⟩
  rw [ENNReal.coe_inv (Real.toNNReal_pos.2 hε).ne', mul_comm,
    ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl ?_) (Or.inl ENNReal.coe_ne_top)]
  · exact h3
  · exact ENNReal.coe_ne_zero.2 (Real.toNNReal_pos.2 hε).ne'

/-- Bessel's inequality for a family whose Gram matrix passes Schur's test. -/
private theorem sum_sq_inner_le {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ι → H) {g : ι → ι → ℝ} (hgsymm : ∀ x y, g x y = g y x)
    {E : ℝ} (hE : 0 ≤ E) (hgrow : ∀ (x : ι) (T : Finset ι), ∑ y ∈ T, g x y ≤ E)
    (hv : ∀ x y, ‖inner ℂ (v x) (v y)‖ ≤ g x y) (w : H) (d : ι → ℂ)
    (hd : ∀ x, d x = inner ℂ (v x) w) (T : Finset ι) :
    ∑ x ∈ T, ‖d x‖ ^ 2 ≤ E * ‖w‖ ^ 2 := by
  set D : ℝ := ∑ x ∈ T, ‖d x‖ ^ 2 with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ by positivity
  set u : H := ∑ x ∈ T, d x • v x with hu
  have h1 : inner ℂ u w = (D : ℂ) := by
    rw [hu, sum_inner, hD, ofReal_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [inner_smul_left, ← hd, mul_comm, mul_conj', ofReal_pow]
  have h2 : D ≤ ‖u‖ * ‖w‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) u w
    rwa [h1, Complex.norm_of_nonneg hD0] at this
  have h3 : ‖u‖ ^ 2 ≤ E * D := by
    have h4 : inner ℂ u u = ∑ x ∈ T, ∑ y ∈ T, conj (d x) * (d y * inner ℂ (v x) (v y)) := by
      conv_lhs => rw [hu]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [inner_smul_left, inner_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [inner_smul_right]
    have h5 : ‖u‖ ^ 2 ≤ ∑ x ∈ T, ∑ y ∈ T, (‖d x‖ ^ 2 * g x y + ‖d y‖ ^ 2 * g x y) / 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) u, h4]
      refine (RCLike.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum
        fun x _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)))
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      have h7 : ‖d x‖ * ‖d y‖ ≤ (‖d x‖ ^ 2 + ‖d y‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖d x‖ - ‖d y‖)]
      calc ‖d x‖ * (‖d y‖ * ‖inner ℂ (v x) (v y)‖)
          = ‖d x‖ * ‖d y‖ * ‖inner ℂ (v x) (v y)‖ := (mul_assoc _ _ _).symm
        _ ≤ (‖d x‖ ^ 2 + ‖d y‖ ^ 2) / 2 * g x y :=
          mul_le_mul h7 (hv x y) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h8 : ∑ x ∈ T, ∑ y ∈ T, ‖d x‖ ^ 2 * g x y ≤ E * D := by
      rw [hD, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← Finset.mul_sum, mul_comm E]
      exact mul_le_mul_of_nonneg_left (hgrow x T) (by positivity)
    have h9 : ∑ x ∈ T, ∑ y ∈ T, ‖d y‖ ^ 2 * g x y =
        ∑ x ∈ T, ∑ y ∈ T, ‖d x‖ ^ 2 * g x y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hgsymm]
    refine h5.trans ?_
    simp only [← Finset.sum_div, Finset.sum_add_distrib]
    rw [h9]
    linarith
  rcases hD0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  refine le_of_mul_le_mul_left ?_ h0
  calc D * D ≤ (‖u‖ * ‖w‖) * (‖u‖ * ‖w‖) := mul_le_mul h2 h2 hD0 (by positivity)
    _ = ‖u‖ ^ 2 * ‖w‖ ^ 2 := by ring
    _ ≤ E * D * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    _ = D * (E * ‖w‖ ^ 2) := by ring

/-- If the Gram matrix of a relatively separated set is bounded below in `ℓ^∞`, it is bounded
below in `ℓ²`, on bounded sequences (Sjöstrand's lemma). -/
private theorem exists_tsum_sq_le_of_boundedBelow {φ : Cn n → ℝ} (hφ : IsWeight m M φ)
    {Λ : Set (Cn n)} {N : ℕ} (hN : IsRelSep N ((↑) : Λ → Cn n)) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ c : Λ → ℂ, lpNorm ∞ c = 1 → ∃ z ∈ Λ, ε ≤ ‖∑' a : Λ, c a * normKernel φ z a‖) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ c : Λ → ℂ, lpNorm ∞ c < ∞ →
      ∑' y, ‖c y‖ₑ ^ 2 ≤ A ^ 2 * ∑' x : Λ, ‖∑' y : Λ, normKernel φ x y * c y‖ₑ ^ 2 := by
  have := hN.countable
  obtain ⟨c₀, C, hc₀, -, hker⟩ := exists_normKernel_bounds n hφ.pos M
  set G : (Λ → ℂ) → Λ → ℂ := fun c x ↦ ∑' y : Λ, normKernel φ x y * c y
  have hlow := lpNorm_le_of_boundedBelow hε h
  -- Sjöstrand's lemma gives the lower bound in `ℓ²`
  set Θ : Cn n → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (C * Real.exp (-c₀ * ‖u‖))
  obtain ⟨W, hW, hWc⟩ := exists_envelope_of_boundedBelow (E := Cn n)
    (amalgamNorm_exp_lt_top C hc₀) N (ε.toNNReal⁻¹)
  have hpt : ∀ c : Λ → ℂ, lpNorm ∞ c < ∞ →
      ∀ y : Λ, ‖c y‖ₑ ≤ ∑' x : Λ, W ((x : Cn n) - y) * ‖G c x‖ₑ := by
    refine hWc (I := Λ) (J := Λ) (↑) (↑) hN hN (fun x y ↦ normKernel φ x y) (fun x y ↦ ?_) ∞
      le_top fun c hc ↦ hlow c ?_
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hker φ hφ).2 _ _)
    · obtain ⟨b, hb⟩ := (hc.image fun x ↦ ‖c x‖₊).bddAbove
      rw [lpNorm, ite_eq_left rfl]
      refine lt_of_le_of_lt (iSup_le fun x ↦ ?_) (ENNReal.coe_lt_top (r := b))
      rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe]
      rcases eq_or_ne (c x) 0 with h0 | h0
      · simp [h0]
      · exact hb ⟨x, h0, rfl⟩
  obtain ⟨C₁, hC₁⟩ := exists_tsum_le (Cn n)
  set A : ℝ≥0∞ := C₁ * N * amalgamNorm W + C₁ * N * amalgamNorm (fun u ↦ W (-u)) with hA
  have hAtop : A ≠ ∞ := by
    have h1 : (C₁ : ℝ≥0∞) * N ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top N)
    rw [hA, amalgamNorm_comp_neg]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top h1 hW.ne, ENNReal.mul_ne_top h1 hW.ne⟩
  refine ⟨A, hAtop, ?_⟩
  change ∀ c : Λ → ℂ, lpNorm ∞ c < ∞ → ∑' y, ‖c y‖ₑ ^ 2 ≤ A ^ 2 * ∑' x, ‖G c x‖ₑ ^ 2
  intro c hc
  have hrow : ∀ y : Λ, ∑' x : Λ, W ((x : Cn n) - y) ≤ A := fun y ↦
    (hC₁ W N _ hN (y : Cn n)).trans le_self_add
  have hcol : ∀ x : Λ, ∑' y : Λ, W ((x : Cn n) - y) ≤ A := fun x ↦ by
    refine le_trans ?_ (le_add_self.trans_eq hA.symm)
    refine le_of_eq_of_le (tsum_congr fun y ↦ ?_) (hC₁ (fun u ↦ W (-u)) N _ hN (x : Cn n))
    rw [neg_sub]
  have hS := lpE_tsum_mul_le (I := Λ) (J := Λ) (k := fun y x ↦ W ((x : Cn n) - y)) (C := A)
    hrow hcol (p := 2) one_le_two (fun x ↦ ‖G c x‖ₑ)
  have hle : lpE 2 (fun y ↦ ‖c y‖ₑ) ≤ A * lpE 2 (fun x ↦ ‖G c x‖ₑ) := by
    refine le_trans ?_ hS
    simp only [lpE, ENNReal.ofNat_ne_top, ↓reduceIte]
    exact ENNReal.rpow_le_rpow
      (tsum_le_tsum fun y ↦ ENNReal.rpow_le_rpow (hpt c hc y) ENNReal.toReal_nonneg)
      (by positivity)
  have hsq : ∀ g : Λ → ℝ≥0∞, lpE 2 g ^ 2 = ∑' x, g x ^ 2 := fun g ↦ by
    simp only [lpE, ENNReal.ofNat_ne_top, ↓reduceIte, ENNReal.toReal_ofNat, ENNReal.rpow_two]
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have := pow_le_pow_left hle 2
  rwa [mul_pow, hsq, hsq] at this

/-- If the Gram matrix of a separated set is bounded below on the finitely supported bounded
sequences, the set is interpolating. -/
theorem isInterpolatingSeq_of_boundedBelow {φ : Cn n → ℝ} (hφ : IsWeight m M φ)
    {Λ : Set (Cn n)} (hΛ : IsSeparated Λ) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ c : Λ → ℂ, lpNorm ∞ c = 1 → ∃ z ∈ Λ, ε ≤ ‖∑' a : Λ, c a * normKernel φ z a‖) :
    IsInterpolatingSeq φ ∞ Λ := by
  have hrel : IsRelativelySeparated Λ := hΛ.isRelativelySeparated
  obtain ⟨N, hN⟩ := isRelativelySeparated_iff.1 hrel
  have : Countable Λ := hN.countable
  obtain ⟨c₀, C, hc₀, hC, hker⟩ := exists_normKernel_bounds n hφ.pos M
  obtain ⟨E, hE⟩ := exists_tsum_exp_le n N C hc₀
  set G : (Λ → ℂ) → Λ → ℂ := fun c x ↦ ∑' y : Λ, normKernel φ x y * c y
  obtain ⟨A, hAtop, hℓ2⟩ := exists_tsum_sq_le_of_boundedBelow hφ hN hε h
  -- the Gram matrix is bounded below on the finitely supported sequences
  set v : Λ → Lp ℂ 2 (volume : Measure (Cn n)) := fun x ↦ kHat hφ x
  have hinner : ∀ x y : Λ, inner ℂ (v x) (v y) = normKernel φ x y := fun x y ↦
    inner_kHat_kHat hφ x y
  set a : ℝ := (A.toReal ^ 2 * E + 1)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  refine isInterpolatingSeq_of_gram hφ hrel ha0 (fun c ↦ ?_) le_top
  classical
  set w : Lp ℂ 2 (volume : Measure (Cn n)) := ∑ y ∈ c.support, c y • v y with hw
  have hGw : ∀ x : Λ, G c x = inner ℂ (v x) w := fun x ↦ by
    have h1 : G c x = ∑ y ∈ c.support, normKernel φ x y * c y :=
      tsum_eq_sum fun y hy ↦ by rw [Finsupp.notMem_support_iff.1 hy, mul_zero]
    rw [h1, hw, inner_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [inner_smul_right, hinner, mul_comm]
  have hQ : (∑ x ∈ c.support, ∑ y ∈ c.support, conj (c x) * normKernel φ x y * c y).re =
      ‖w‖ ^ 2 := by
    have h1 : (∑ x ∈ c.support, ∑ y ∈ c.support, conj (c x) * normKernel φ x y * c y) =
        inner ℂ w w := by
      conv_rhs => arg 2; rw [hw]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [inner_smul_left, ← hGw]
      have h2 : G c x = ∑ y ∈ c.support, normKernel φ x y * c y :=
        tsum_eq_sum fun y hy ↦ by rw [Finsupp.notMem_support_iff.1 hy, mul_zero]
      rw [h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ mul_assoc _ _ _
    rw [h1]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) w
  have hbessel : ∀ T : Finset Λ, ∑ x ∈ T, ‖G c x‖ ^ 2 ≤ E * ‖w‖ ^ 2 := fun T ↦ by
    have hgrow : ∀ (x : Λ) (T : Finset Λ),
        ∑ y ∈ T, C * Real.exp (-c₀ * ‖(x : Cn n) - y‖) ≤ (E : ℝ) := by
      intro x T
      have h1 := (sum_le_tsum T).trans (hE _ hN (x : Cn n))
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ by positivity] at h1
      simpa only [ENNReal.coe_toReal] using
        (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).1 h1
    exact sum_sq_inner_le v (g := fun x y ↦ C * Real.exp (-c₀ * ‖(x : Cn n) - y‖))
      (fun x y ↦ by simp only [norm_sub_rev]) E.coe_nonneg hgrow
      (fun x y ↦ (hinner x y).symm ▸ (hker φ hφ).2 _ _) w (G c) hGw T
  -- conclusion
  have hcb : lpNorm ∞ (c : Λ → ℂ) < ∞ := by
    rw [lpNorm, ite_eq_left rfl]
    refine lt_of_le_of_lt (b := ∑ y ∈ c.support, ‖c y‖ₑ) (iSup_le fun y ↦ ?_)
      (ENNReal.sum_lt_top.2 fun y _ ↦ eNorm_lt_top)
    by_cases hy : y ∈ c.support
    · exact Finset.single_le_sum (f := fun y ↦ ‖c y‖ₑ) (fun _ _ ↦ zero_le) hy
    · rw [Finsupp.notMem_support_iff.1 hy, eNorm_zero]
      exact zero_le
  have hsq : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z ↦ by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hGsum : ∑' x, ‖G c x‖ₑ ^ 2 ≤ ENNReal.ofReal (E * ‖w‖ ^ 2) := by
    refine CompleteLattice.summable.tsum_le_of_sum_le fun T ↦ ?_
    simp only [hsq]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ by positivity]
    exact ENNReal.ofReal_le_ofReal (hbessel T)
  have hmain : ∑ x ∈ c.support, ‖c x‖ ^ 2 ≤ A.toReal ^ 2 * (E * ‖w‖ ^ 2) := by
    have h1 : ENNReal.ofReal (∑ x ∈ c.support, ‖c x‖ ^ 2) ≤
        A ^ 2 * ENNReal.ofReal (E * ‖w‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ by positivity]
      simp only [← hsq]
      exact (sum_le_tsum _).trans ((hℓ2 c hcb).trans (mul_le_mul' le_rfl hGsum))
    rw [← ENNReal.ofReal_toReal hAtop, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    simpa only [ENNReal.coe_toReal] using h1
  rw [hQ, ha, inv_mul_le_iff₀ (by positivity)]
  refine hmain.trans ?_
  nlinarith [sq_nonneg ‖w‖]

end SD
