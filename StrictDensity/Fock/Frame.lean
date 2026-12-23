/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.Frame.Localizable
public import StrictDensity.Fock.Frame.Trace
public import StrictDensity.Abstract.Density

/-!
# Weighted Fock spaces are localizable

Proposition 7.7, the universality of sampling and interpolating sets (Theorem 3.4), the non-strict
density conditions (Theorem 2.1) and Corollary 2.3.

## Implementation notes

The passage from `f ∈ A^p_φ` to `f e^{-φ}` is in `Frame/Basic`, the localized frame of
Proposition 7.7 in `Frame/Localizable`, and the tools for Theorem 2.1 in `Frame/Trace`. In
Theorem 2.1 the abstract pseudo-inverse is applied in the Hilbert space `V²_φ`, on which the lower
frame bound holds. The proofs of `one_le_lowerDensity` and `upperDensity_le_one` do not use the
hypothesis `NeZero n`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

variable {m M : ℝ} {φ : Cn n → ℝ} {Λ : Set (Cn n)}

/-- **Proposition 7.7.** `V²_φ` is a uniformly localizable reproducing kernel Hilbert space, and its
range spaces are the spaces `V^p_φ = {g e^{-φ} : g ∈ A^p_φ}`. -/
theorem exists_isLocalizedFrame (hφ : IsWeight m M φ) :
    ∃ (Γ : Set (Cn n)) (Θ : Cn n → ℝ≥0∞) (F : Γ → Cn n → ℂ),
      IsLocalizedFrame (fockSubmodule φ) Γ Θ F ∧ IsUniformlyLocalized F ∧
      ∀ p : ℝ≥0∞, 1 ≤ p →
        rangeSpace F p = {f | ∃ g, MemFock φ p g ∧ f = fun z ↦ g z * (Real.exp (-φ z) : ℂ)} := by
  obtain ⟨Γ, Θ, F, hF, -, hrange⟩ := exists_frame_data hφ
  refine ⟨Γ, Θ, F, hF, fun ε hε ↦ ?_, hrange⟩
  set V₁ : ℝ≥0∞ := volume (ball (0 : Cn n) 1) 
  have hV₁t : V₁ ≠ ∞ := measure_ball_lt_top.ne
  set ε' : ℝ := ε / (V₁.toReal + 1) with hε'
  have hε0 : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hosc⟩ := exists_abs_sub_le n M hε0
  refine ⟨δ, hδ, fun f hf h1 x y hxy ↦ ?_⟩
  rw [hrange ∞ le_top] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  have h2 (z : Cn n) : ENNReal.ofReal (‖g z‖ * Real.exp (-φ z)) ≤ 1 := by
    rw [← fockNorm_eq_eLpNorm_wt hφ.continuous hg.1.continuous, fockNorm, ite_eq_left rfl] at h1
    exact (le_iSup (fun z ↦ ENNReal.ofReal (‖g z‖ * Real.exp (-φ z))) z).trans h1
  have h3 : ∫⁻ z in ball x 1, ENNReal.ofReal (‖g z‖ * Real.exp (-φ z)) ≤ V₁ := by
    refine (lintegral_mono h2).trans_eq ?_
    rw [setLIntegral_const, one_mul, Measure.addHaar_ball_center]
  have h4 := (hosc m φ hφ g hg.1 x y hxy).trans (mul_le_mul_right h3 _)
  conv_rhs at h4 => rw [← ENNReal.ofReal_toReal hV₁t]
  rw [← ENNReal.ofReal_mul hε0.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  rw [norm_wt, norm_wt]
  refine h4.trans ?_
  rw [hε', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [ENNReal.toReal_nonneg (a := V₁)]

/-- A sampling set for `A^p_φ`, `p < ∞`, is relatively separated. -/
theorem isRelativelySeparated_of_isSamplingSeq (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (h : IsSamplingSeq φ p Λ) : IsRelativelySeparated Λ := by
  classical
  obtain ⟨c, C, hc, hC, hker⟩ := exists_normKernel_bounds n hφ.pos M
  obtain ⟨hdiag, hdec⟩ := hker φ hφ
  obtain ⟨B, hB⟩ := exists_fockNorm_kfun_le n hφ.pos M hp
  obtain ⟨K, hK⟩ := h
  set V₁ : ℝ≥0∞ := volume (ball (0 : Cn n) 1)
  have hV₁t : V₁ ≠ ∞ := measure_ball_lt_top.ne
  set ε : ℝ := c / (2 * (C * V₁.toReal + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨δ, hδ, hosc⟩ := exists_abs_sub_le n M hε0
  have hc2 : ENNReal.ofReal (c / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (half_pos hc)).ne'
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have ht : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  -- the normalized kernel at `x` is large near `x`
  have hlow (x y : Cn n) (hy : dist x y ≤ δ) : c / 2 ≤ ‖normKernel φ y x‖ := by
    have h1 := hosc m φ hφ (kfun φ x) (differentiable_kfun hφ x) x y hy
    have h2 (z : Cn n) : ‖kfun φ x z‖ * Real.exp (-φ z) = ‖normKernel φ z x‖ := by
      rw [← norm_wt, wt_kfun]
    simp only [h2] at h1
    have h3 : ∫⁻ z in ball x 1, ENNReal.ofReal ‖normKernel φ z x‖ ≤ ENNReal.ofReal C * V₁ := by
      have h4 (z : Cn n) : ENNReal.ofReal ‖normKernel φ z x‖ ≤ ENNReal.ofReal C := by
        refine ENNReal.ofReal_le_ofReal ((hdec z x).trans (mul_le_of_le_one_right hC.le
          (Real.exp_le_one_iff.2 ?_)))
        have := mul_nonneg hc.le (norm_nonneg (z - x))
        linarith
      refine (lintegral_mono h4).trans_eq ?_
      rw [setLIntegral_const, Measure.addHaar_ball_center]
    have h5 := h1.trans (mul_le_mul_right h3 _)
    rw [← ENNReal.ofReal_toReal hV₁t, ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul hε0.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
    have h6 : ε * (C * V₁.toReal) ≤ c / 2 := by
      have : 0 ≤ C * V₁.toReal := by positivity
      rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have h8 : c ≤ ‖normKernel φ x x‖ := (hdiag x).trans (re_le_norm _)
    linarith [le_abs_self (‖normKernel φ x x‖ - ‖normKernel φ y x‖)]
  -- hence a ball of radius `δ` contains boundedly many points
  set R : ℝ≥0∞ := (K * B : ℝ≥0∞) ^ p.toReal / ENNReal.ofReal (c / 2) ^ p.toReal with hR
  have hRt : R ≠ ∞ := ENNReal.div_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ht.le (ENNReal.mul_ne_top ENNReal.coe_ne_top
      ENNReal.coe_ne_top))
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc2) ENNReal.ofReal_ne_top).ne'
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hRt
  have hcount (x : Cn n) : (Λ ∩ ball x δ).encard ≤ N := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨t, htsub, htcard⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htfin : t.Finite := finite_of_encard_eq_coe (k := N + 1) (by simpa using htcard)
    have hcard : htfin.toFinset.card = N + 1 := by
      have := htfin.encard_eq_coe_toFinset_card
      rw [htcard] at this
      exact_mod_cast this.symm
    have h1 : seqNorm φ p Λ (kfun φ x) ≤ K * B :=
      (hK _ (memFock_kfun hφ hp x)).2.trans (mul_le_mul_right (hB φ hφ x) _)
    rw [seqNorm_eq_lpNorm_wt, wt_kfun, lpNorm, ite_eq_right hp'] at h1
    have h2 := ENNReal.rpow_le_rpow h1 ht.le
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ ht.ne', ENNReal.rpow_one] at h2
    set u : Finset Λ := htfin.toFinset.subtype (· ∈ Λ) with hu
    have hucard : u.card = N + 1 := by
      rw [hu, Finset.card_subtype, Finset.filter_true_of_mem, hcard]
      exact fun a ha ↦ (htsub (htfin.mem_toFinset.1 ha)).1
    have h3 : ((N + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (c / 2) ^ p.toReal ≤
        (K * B : ℝ≥0∞) ^ p.toReal := by
      refine le_trans ?_ ((_root_.sum_le_tsum u).trans h2)
      rw [← hucard, ← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun a ha ↦ ENNReal.rpow_le_rpow ?_ ht.le
      have ha' : (a : Cn n) ∈ t := htfin.mem_toFinset.1 (Finset.mem_subtype.1 ha)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hlow x a (mem_ball'.1 (htsub ha').2).le)
    have h4 : ((N + 1 : ℕ) : ℝ≥0∞) ≤ R := by
      rw [hR, ENNReal.le_div_iff_mul_le (.inl (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc2)
        ENNReal.ofReal_ne_top).ne') (.inl (ENNReal.rpow_ne_top_of_nonneg ht.le
          ENNReal.ofReal_ne_top))]
      exact h3
    have h5 := h4.trans_lt hN
    rw [Nat.cast_lt] at h5
    omega
  -- cover the unit ball by finitely many balls of radius `δ`
  obtain ⟨s, -, hsfin, hs⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : Cn n) 1) hδ
  refine ⟨hsfin.toFinset.card * N, fun x ↦ ?_⟩
  have hsub : Λ ∩ ball x 1 ⊆ ⋃ e ∈ hsfin.toFinset, Λ ∩ ball (x + e) δ := by
    intro a ha
    have h1 : a - x ∈ closedBall (0 : Cn n) 1 := by
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]
      exact (mem_ball.1 ha.2).le
    obtain ⟨e, he, hae⟩ := mem_iUnion₂.1 (hs h1)
    refine mem_iUnion₂.2 ⟨e, hsfin.mem_toFinset.2 he, ha.1, ?_⟩
    rw [mem_ball, dist_eq_norm] at hae ⊢
    rwa [← sub_sub]
  refine (encard_le_encard hsub).trans ?_
  refine (Finset.set_encard_biUnion_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (N : ℕ∞) fun e _ ↦ hcount (x + e)).trans_eq ?_
  rw [nsmul_eq_mul, Nat.cast_mul]

/-- **Theorem 3.4 (a).** For `p = ∞` the set has to be relatively separated: `Λ = ℂⁿ` is a sampling
set for `A^∞_φ` only. -/
theorem isSamplingSeq_of_isSamplingSeq (hφ : IsWeight m M φ) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hq : 1 ≤ q) (hΛ : p = ∞ → IsRelativelySeparated Λ) (h : IsSamplingSeq φ p Λ) :
    IsSamplingSeq φ q Λ := by
  have hrel : IsRelativelySeparated Λ := by
    by_cases hp' : p = ∞
    · exact hΛ hp'
    · exact isRelativelySeparated_of_isSamplingSeq hφ hp hp' h
  obtain ⟨Γ, -, F, -, ⟨Θ', G, hK⟩, hrange⟩ := exists_frame_data hφ
  rw [isSamplingSeq_iff_wt hφ.continuous, ← hrange p hp] at h
  rw [isSamplingSeq_iff_wt hφ.continuous, ← hrange q hq]
  exact hK.isSamplingFor_of_isSamplingFor hrel hp hq h

/-- **Theorem 3.4 (b).** -/
theorem isInterpolatingSeq_of_isInterpolatingSeq (hφ : IsWeight m M φ) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hq : 1 ≤ q) (h : IsInterpolatingSeq φ p Λ) : IsInterpolatingSeq φ q Λ := by
  have hrel : IsRelativelySeparated Λ :=
    (isSeparated_of_isInterpolatingSeq hφ hp h).isRelativelySeparated
  obtain ⟨Γ, -, F, -, ⟨Θ', G, hK⟩, hrange⟩ := exists_frame_data hφ
  rw [isInterpolatingSeq_iff_wt, ← hrange p hp] at h
  rw [isInterpolatingSeq_iff_wt, ← hrange q hq]
  exact hK.isInterpolatingFor_of_isInterpolatingFor hrel hp hq h

/-- For `p = ∞` a set that contains a sampling set is a sampling set. -/
theorem isSamplingSeq_top_of_subset {Λ' : Set (Cn n)} (h : IsSamplingSeq φ ∞ Λ') (hΛ : Λ' ⊆ Λ) :
    IsSamplingSeq φ ∞ Λ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 1, fun f hf ↦ ⟨?_, ?_⟩⟩
  · refine (hC f hf).1.trans (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_left _ _)) ?_)
    simp only [seqNorm, ite_eq_left]
    exact biSup_mono fun _ h ↦ hΛ h
  · refine le_trans ?_ (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 (le_max_right _ _)))
    simp only [seqNorm, fockNorm, ite_eq_left]
    exact iSup₂_le fun s _ ↦ le_iSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) s

/-- For `p = ∞` a sampling set contains a separated sampling set. -/
theorem exists_separated_isSamplingSeq_subset (hφ : IsWeight m M φ) (h : IsSamplingSeq φ ∞ Λ) :
    ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ IsSamplingSeq φ ∞ Λ' := by
  obtain ⟨C, hC⟩ := h
  set V₁ : ℝ≥0∞ := volume (ball (0 : Cn n) 1)
  have hV₁t : V₁ ≠ ∞ := measure_ball_lt_top.ne
  set ε : ℝ := 1 / (2 * (C + 1) * (V₁.toReal + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨δ, hδ, hosc⟩ := exists_abs_sub_le n M hε0
  obtain ⟨Λ', hsub, hsep, hnet⟩ := exists_separated_net Λ hδ
  refine ⟨Λ', hsub, ⟨δ, hδ, hsep⟩, max (2 * C) 1, fun f hf ↦ ⟨?_, ?_⟩⟩
  swap
  · refine le_trans ?_ (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 (le_max_right _ _)))
    simp only [seqNorm, fockNorm, ite_eq_left]
    exact iSup₂_le fun s _ ↦ le_iSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) s
  set S := fockNorm φ ∞ f with hS
  set T := seqNorm φ ∞ Λ' f with hT
  have hSt : S ≠ ∞ := hf.2.ne
  have hle (z : Cn n) : ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ S := by
    rw [hS, fockNorm, ite_eq_left rfl]
    exact le_iSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) z
  -- the oscillation is at most `S / (2 (C + 1))`
  set η : ℝ≥0∞ := ENNReal.ofReal ε * (S * V₁) with hη
  have hη' : (C : ℝ≥0∞) * η ≤ S / 2 := by
    have h1 : (C : ℝ≥0∞) * (ENNReal.ofReal ε * V₁) ≤ 2⁻¹ := by
      rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by
          rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hV₁t,
        ← ENNReal.ofReal_mul hε0.le, ← ENNReal.ofReal_mul C.coe_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : (C : ℝ) * V₁.toReal ≤ (C + 1) * (V₁.toReal + 1) :=
        mul_le_mul (by linarith) (by linarith) ENNReal.toReal_nonneg (by positivity)
      rw [hε, div_mul_eq_mul_div, one_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    calc (C : ℝ≥0∞) * η = C * (ENNReal.ofReal ε * V₁) * S := by rw [hη]; ring
      _ ≤ 2⁻¹ * S := mul_le_mul_left h1 _
      _ = S / 2 := by rw [ENNReal.div_eq_inv_mul]
  have h1 : seqNorm φ ∞ Λ f ≤ T + η := by
    rw [hT]
    simp only [seqNorm, ite_eq_left]
    refine iSup₂_le fun a ha ↦ ?_
    obtain ⟨b, hb, hab⟩ := hnet a ha
    have h2 := hosc m φ hφ f hf.1 a b hab.le
    have h3 : ∫⁻ x in ball a 1, ENNReal.ofReal (‖f x‖ * Real.exp (-φ x)) ≤ S * V₁ := by
      refine (lintegral_mono hle).trans_eq ?_
      rw [setLIntegral_const, Measure.addHaar_ball_center]
    refine le_trans ?_ (add_le_add (le_iSup₂ (f := fun s (_ : s ∈ Λ') ↦
      ENNReal.ofReal (‖f s‖ * Real.exp (-φ s))) b hb) (h2.trans (mul_le_mul_right h3 _)))
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    linarith [le_abs_self (‖f a‖ * Real.exp (-φ a) - ‖f b‖ * Real.exp (-φ b))]
  have h2 : S ≤ C * T + S / 2 := by
    refine (hC f hf).1.trans ((mul_le_mul_right h1 _).trans ?_)
    rw [mul_add]
    exact add_le_add le_rfl hη'
  have h3 : S / 2 ≤ C * T := by
    refine (ENNReal.add_le_add_iff_right (a := S / 2) (ENNReal.div_ne_top hSt two_ne_zero)).1 ?_
    rwa [ENNReal.add_halves]
  calc S = S / 2 * 2 := (ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ C * T * 2 := mul_le_mul_left h3 _
    _ = ((2 * C : ℝ≥0) : ℝ≥0∞) * T := by
      rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
      ring
    _ ≤ _ := mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_left _ _)) _

/-- Sampling sets satisfy a pointwise inequality with an envelope. -/
theorem exists_envelope_of_isSamplingSeq (hφ : IsWeight m M φ) (hΛ : IsRelativelySeparated Λ)
    (h : IsSamplingSeq φ ∞ Λ) :
    ∃ W : Cn n → ℝ≥0∞, amalgamNorm W < ∞ ∧ ∀ f, MemFock φ ∞ f → ∀ z,
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
        ∑' a : Λ, W (a - z) * ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) := by
  obtain ⟨Γ, -, F, -, ⟨Θ', G, hK⟩, hrange⟩ := exists_frame_data hφ
  rw [isSamplingSeq_iff_wt hφ.continuous, ← hrange ∞ le_top] at h
  obtain ⟨W, hW, hWs⟩ := hK.exists_envelope_of_isSamplingFor hΛ le_top h
  refine ⟨W, hW, fun f hf z ↦ ?_⟩
  have := hWs (wt φ f) (by rw [hrange ∞ le_top]; exact ⟨f, hf, rfl⟩) z
  simpa only [enorm_wt] using this

/-- The pointwise inequality implies sampling for all exponents. -/
theorem isSamplingSeq_of_envelope (hφ : IsWeight m M φ) (hΛ : IsRelativelySeparated Λ)
    {W : Cn n → ℝ≥0∞} (hW : amalgamNorm W < ∞)
    (h : ∀ f, MemFock φ ∞ f → ∀ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
      ∑' a : Λ, W (a - z) * ENNReal.ofReal (‖f a‖ * Real.exp (-φ a))) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsSamplingSeq φ p Λ := by
  obtain ⟨Γ, -, F, -, ⟨Θ', G, hK⟩, hrange⟩ := exists_frame_data hφ
  rw [isSamplingSeq_iff_wt hφ.continuous, ← hrange p hp]
  refine hK.isSamplingFor_of_envelope hΛ hW (fun f hf x ↦ ?_) hp
  rw [hrange ∞ le_top] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  simpa only [enorm_wt] using h g hg x

/-- The Gram matrix of an interpolating set has a localized inverse. -/
theorem exists_gram_inverse_of_isInterpolatingSeq (hφ : IsWeight m M φ)
    (h : IsInterpolatingSeq φ ∞ Λ) :
    ∃ (W : Cn n → ℝ≥0∞) (B : Λ → Λ → ℂ), amalgamNorm W < ∞ ∧ (∀ a b, ‖B a b‖ₑ ≤ W (a - b)) ∧
      open scoped Classical in
        (∀ a b : Λ, ∑' x : Λ, B a x * normKernel φ x b = if a = b then 1 else 0) ∧
          ∀ a b : Λ, ∑' x : Λ, normKernel φ a x * B x b = if a = b then 1 else 0 := by
  have hrel : IsRelativelySeparated Λ :=
    (isSeparated_of_isInterpolatingSeq hφ le_top h).isRelativelySeparated
  obtain ⟨Γ, -, F, -, ⟨Θ', G, hK⟩, hrange⟩ := exists_frame_data hφ
  rw [isInterpolatingSeq_iff_wt, ← hrange ∞ le_top] at h
  obtain ⟨W, B, hW, hB, h1, h2⟩ := hK.exists_gram_inverse_of_isInterpolatingFor hrel le_top h
  refine ⟨W, B, hW, hB, fun a b ↦ (h1 a b).trans ?_, fun a b ↦ (h2 a b).trans ?_⟩ <;>
    split_ifs <;> rfl

/-- Localized Lagrange functions solve the interpolation problem. -/
theorem isInterpolatingSeq_of_lagrange (hφ : IsWeight m M φ) (hΛ : IsRelativelySeparated Λ)
    {W : Cn n → ℝ≥0∞} (hW : amalgamNorm W < ∞) {l : Λ → Cn n → ℂ}
    (hl : ∀ a, Differentiable ℂ (l a))
    (hlW : ∀ a z, ENNReal.ofReal (‖l a z‖ * Real.exp (-φ z)) ≤ W (z - a))
    (hl1 : open scoped Classical in
      ∀ a b : Λ, l a b = if a = b then (Real.exp (φ a) : ℂ) else 0)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : IsInterpolatingSeq φ p Λ := by
  obtain ⟨Γ, -, F, -, ⟨Θ', G, hK⟩, hrange⟩ := exists_frame_data hφ
  rw [isInterpolatingSeq_iff_wt, ← hrange p hp]
  obtain ⟨CW, hCW⟩ := exists_forall_le_of_amalgamNorm_lt_top hW
  refine hK.isInterpolatingFor_of_lagrange hΛ hW (l := fun a ↦ wt φ (l a)) (fun a ↦ ?_)
    (fun a x ↦ ?_) (fun a b ↦ ?_) hp
  · rw [hrange ∞ le_top]
    refine ⟨l a, ⟨hl a, ?_⟩, rfl⟩
    rw [fockNorm, ite_eq_left rfl]
    exact (iSup_le fun z ↦ (hlW a z).trans (hCW _)).trans_lt ENNReal.coe_lt_top
  · rw [enorm_wt]
    exact hlW a x
  · rw [wt, hl1]
    split_ifs with hab
    · rw [hab, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
    · rw [zero_mul]

/-- If the finitely supported sequences satisfy `a ‖c‖² ≤ ⟨G c, c⟩` for the Gram matrix `G` of a
relatively separated set, the set is interpolating. -/
theorem isInterpolatingSeq_of_gram (hφ : IsWeight m M φ) (hΛ : IsRelativelySeparated Λ) {a : ℝ}
    (ha : 0 < a)
    (h : ∀ c : Λ →₀ ℂ, a * ∑ x ∈ c.support, ‖c x‖ ^ 2 ≤
      (∑ x ∈ c.support, ∑ y ∈ c.support, conj (c x) * normKernel φ x y * c y).re)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : IsInterpolatingSeq φ p Λ := by
  obtain ⟨c, C, hc, -, hker⟩ := exists_normKernel_bounds n hφ.pos M
  obtain ⟨-, hdec⟩ := hker φ hφ
  obtain ⟨N, hN⟩ := isRelativelySeparated_iff.1 hΛ
  obtain ⟨W, hW, hinv⟩ := exists_localized_inverse (E := Cn n)
    (amalgamNorm_expEnv_lt_top C hc) N ha
  obtain ⟨B, hB, -, hGB⟩ := hinv (J := Λ) (fun x ↦ (x : Cn n)) hN (fun x ↦ kHat hφ x)
    (fun i j ↦ by
      rw [inner_kHat_kHat]
      exact enorm_le_expEnv (hdec _ _)) (fun d ↦ by
      refine (h d).trans (le_of_eq ?_)
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      congr 1
      rw [sum_inner]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, inner_kHat_kHat]
      ring)
  -- the Lagrange functions
  obtain ⟨W', hW', hsum⟩ := exists_tsum_mul_le (E := Cn n) (amalgamNorm_expEnv_lt_top C hc) hW N
  have hle (j : Λ) (z : Cn n) : ∑' x : Λ, ‖normKernel φ z x * B x j‖ₑ ≤ W' (z - j) := by
    refine le_trans (_root_.tsum_le_tsum fun x ↦ ?_) (hsum (fun x : Λ ↦ (x : Cn n)) hN z j)
    rw [eNorm_mul]
    exact mul_le_mul' (enorm_le_expEnv (hdec _ _)) (hB x j)
  obtain ⟨CW, hCW⟩ := exists_forall_le_of_amalgamNorm_lt_top hW
  have hBb (x j : Λ) : ‖B x j‖ ≤ CW := by
    have := (hB x j).trans (hCW _)
    rwa [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff CW.coe_nonneg] at this
  have hg (j : Λ) : ∃ g : Cn n → ℂ, Differentiable ℂ g ∧
      ∀ z, ∑' x : Λ, B x j * normKernel φ z x = wt φ g z :=
    exists_differentiable_tsum_normKernel hφ hΛ (fun x ↦ B x j) fun x ↦ hBb x j
  choose g hgd hg using hg
  refine isInterpolatingSeq_of_lagrange hφ hΛ hW' (l := g) hgd (fun j z ↦ ?_) (fun i j ↦ ?_) hp
  · rw [← enorm_wt, ← hg]
    refine eNorm_tsum_le_tsum_eNorm.trans (le_trans (le_of_eq ?_) (hle j z))
    exact tsum_congr fun x ↦ by rw [mul_comm]
  · have h1 : wt φ (g i) j = if j = i then 1 else 0 := by
      rw [← hg]
      refine (tsum_congr fun x ↦ ?_).trans ((hGB j i).trans (by split_ifs <;> rfl))
      rw [inner_kHat_kHat, mul_comm]
    have h2 : g i j = wt φ (g i) j * (Real.exp (φ j) : ℂ) := by
      rw [wt, mul_assoc, ← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one,
        mul_one]
    rw [h2, h1]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij, zero_mul]

/-- Interpolating sets have localized Lagrange functions. -/
theorem exists_lagrange_of_isInterpolatingSeq (hφ : IsWeight m M φ)
    (h : IsInterpolatingSeq φ ∞ Λ) :
    ∃ (W : Cn n → ℝ≥0∞) (l : Λ → Cn n → ℂ), amalgamNorm W < ∞ ∧ (∀ a, MemFock φ 1 (l a)) ∧
      (∀ a z, ENNReal.ofReal (‖l a z‖ * Real.exp (-φ z)) ≤ W (z - a)) ∧
      open scoped Classical in
        ∀ a b : Λ, l a b = if a = b then (Real.exp (φ a) : ℂ) else 0 := by
  have hrel : IsRelativelySeparated Λ :=
    (isSeparated_of_isInterpolatingSeq hφ le_top h).isRelativelySeparated
  obtain ⟨Γ, -, F, -, ⟨Θ', G, hK⟩, hrange⟩ := exists_frame_data hφ
  rw [isInterpolatingSeq_iff_wt, ← hrange ∞ le_top] at h
  obtain ⟨W, l, hW, hl, hlW, hl1⟩ := hK.exists_lagrange_of_isInterpolatingFor hrel le_top h
  have hl' (a : Λ) : l a ∈ wtSpace φ 1 := hrange 1 le_rfl ▸ hl a
  choose g hg hgl using hl'
  refine ⟨W, g, hW, hg, fun a z ↦ ?_, fun a b ↦ ?_⟩
  · rw [← enorm_wt, ← hgl]
    exact hlW a z
  · have h1 : g a b = l a b * (Real.exp (φ b) : ℂ) := by
      rw [hgl a, wt, mul_assoc, ← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        ofReal_one, mul_one]
    rw [h1, hl1]
    split_ifs with hab
    · rw [one_mul, hab]
    · rw [zero_mul]

/-- The mass of a ball is comparable with its volume. -/
theorem exists_bergmanMass_bounds (n : ℕ) {m : ℝ} (hm : 0 < m) (M : ℝ) :
    ∃ c C : ℝ≥0, 0 < c ∧ ∀ φ : Cn n → ℝ, IsWeight m M φ → ∀ (z : Cn n) (r : ℝ),
      c * volume (ball z r) ≤ bergmanMass φ z r ∧ bergmanMass φ z r ≤ C * volume (ball z r) := by
  obtain ⟨c, C, hc, -, h⟩ := exists_normKernel_bounds n hm M
  refine ⟨c.toNNReal, C.toNNReal, Real.toNNReal_pos.2 hc, fun φ hφ z r ↦ ?_⟩
  obtain ⟨hdiag, hdec⟩ := h φ hφ
  have heq (w : Cn n) : (fockKernel φ w w).re * Real.exp (-2 * φ w) = (normKernel φ w w).re := by
    rw [normKernel, re_mul_ofReal, show -φ w - φ w = -2 * φ w by ring]
  simp only [bergmanMass, heq]
  have h1 (w : Cn n) : (c.toNNReal : ℝ≥0∞) ≤ ENNReal.ofReal (normKernel φ w w).re :=
    ENNReal.ofReal_le_ofReal (hdiag w)
  have h2 (w : Cn n) : ENNReal.ofReal (normKernel φ w w).re ≤ (C.toNNReal : ℝ≥0∞) := by
    refine ENNReal.ofReal_le_ofReal ((re_le_norm _).trans ((hdec w w).trans_eq ?_))
    rw [sub_self, norm_zero, mul_zero, Real.exp_zero, mul_one]
  constructor
  · refine le_of_eq_of_le ?_ (lintegral_mono h1)
    rw [setLIntegral_const]
  · refine (lintegral_mono h2).trans_eq ?_
    rw [setLIntegral_const]

/-! ### Density conditions -/

/-- A sum over the points of `Λ` in a ball, as a finite sum. -/
private lemma tsum_preimage_ball_eq_sum {Λ : Set (Cn n)} {a : Cn n} {r : ℝ} {s : Finset Λ}
    (hs : ∀ x : Λ, x ∈ s ↔ (x : Cn n) ∈ ball a r) (f : Λ → ℂ) :
    ∑' i : (fun x : Λ ↦ (x : Cn n)) ⁻¹' ball a r, f i = ∑ i ∈ s, f i := by
  rw [← Finset.tsum_subtype s f]
  exact (Equiv.subtypeEquivRight fun x ↦ (hs x).symm).tsum_eq fun i : s ↦ f i

/-- **Theorem 2.1 (a).** -/
theorem one_le_lowerDensity [NeZero n] (hφ : IsWeight m M φ) (h : IsSamplingSeq φ 2 Λ) :
    1 ≤ lowerDensity φ Λ := by
  have hrel : IsRelativelySeparated Λ :=
    isRelativelySeparated_of_isSamplingSeq hφ one_le_two ENNReal.ofNat_ne_top h
  obtain ⟨c, C, hc, -, hker⟩ := exists_normKernel_bounds n hφ.pos M
  obtain ⟨-, hdec⟩ := hker φ hφ
  obtain ⟨N, hN⟩ := isRelativelySeparated_iff.1 hrel
  obtain ⟨K, hK⟩ := h
  set a₀ : ℝ := 1 / ((K : ℝ) + 1) ^ 2 with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  obtain ⟨W, hW, hpinv⟩ := exists_localized_pseudoinverse.{0, 0} (E := Cn n)
    (amalgamNorm_expEnv_lt_top C hc) N ha₀0
  have : CompleteSpace (fockSubmodule φ) := (isClosed_fockSubmodule hφ).completeSpace_coe
  set k : Λ → fockSubmodule φ := fun x ↦ ⟨kHat hφ x, kHat_mem hφ x⟩ with hk
  have hgram (i j : Λ) : inner ℂ (k i) (k j) = normKernel φ i j := inner_kHat_kHat hφ i j
  obtain ⟨B, hB, -, hBG, -, hexp⟩ := hpinv (J := Λ) (fun x ↦ (x : Cn n)) hN
    (H := fockSubmodule φ) k
    (fun i j ↦ by
      rw [hgram]
      exact enorm_le_expEnv (hdec _ _)) (fun f ↦ by
      obtain ⟨g, hg, hfg⟩ := exists_memFock_of_mem_fockSubmodule hφ.continuous f.property
      have hcoef (x : Λ) : inner ℂ (k x) f = wt φ g x := inner_kHat hφ hg hfg x
      have h1 : ‖f‖ₑ = fockNorm φ 2 g := by
        rw [fockNorm_eq_eLpNorm_wt hφ.continuous hg.1.continuous, ← eLpNorm_congr_ae hfg,
          ← Lp.eNorm_def]
        rfl
      have h2 := (hK g hg).1
      rw [← h1, seqNorm_eq_lpNorm_wt, lpNorm, ite_eq_right ENNReal.ofNat_ne_top] at h2
      have h3 := pow_le_pow_left h2 2
      rw [mul_pow, ← ENNReal.rpow_natCast ((∑' _, _) ^ _), ← ENNReal.rpow_mul] at h3
      norm_num at h3
      simp only [hcoef]
      have h4 : ENNReal.ofReal a₀ * (K : ℝ≥0∞) ^ 2 ≤ 1 := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow K.coe_nonneg,
          ← ENNReal.ofReal_mul ha₀0.le, ENNReal.ofReal_le_one, ha₀, div_mul_eq_mul_div, one_mul,
          div_le_one (by positivity)]
        exact pow_le_pow_left₀ K.coe_nonneg (by linarith) 2
      rw [ENNReal.ofReal_mul ha₀0.le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      refine (mul_le_mul_right h3 _).trans ?_
      rw [← mul_assoc]
      exact mul_le_of_le_one_left' h4)
  obtain ⟨ε, hε, htr⟩ := exists_trace_sub_le (E := Cn n) (amalgamNorm_expEnv_lt_top C hc) hW N
  obtain ⟨c₁, hc₁, hcount⟩ := exists_count_and_mass hφ hrel
  have hev : ∀ᶠ r in atTop, ENNReal.ofReal (1 - |ε r| / c₁) ≤
      ⨅ z, ((Λ ∩ ball z r).encard : ℝ≥0∞) / bergmanMass φ z r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    refine le_iInf fun z ↦ ?_
    obtain ⟨s, μ, hs, hcard, hmass, hint, hμ⟩ := hcount z r hr
    have hrd : 0 < r ^ Module.finrank ℝ (Cn n) := pow_pos (one_pos.trans_le hr) _
    have hμ0 : 0 < μ := (mul_pos hc₁ hrd).trans_le hμ
    have h1 := htr (normKernel φ) (continuous_normKernel hφ)
      (fun x w ↦ enorm_le_expEnv (hdec x w)) (integral_normKernel_mul_normKernel hφ)
      (J := Λ) (fun x ↦ (x : Cn n)) hN B hB z r hr
    have h2 : ∫ w in ball z r, ∑' q : Λ × Λ, normKernel φ w q.1 * B q.1 q.2 *
        normKernel φ q.2 w = (μ : ℂ) := by
      rw [← hint]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      have h3 := hexp ⟨kHat hφ w, kHat_mem hφ w⟩ ⟨kHat hφ w, kHat_mem hφ w⟩
      simp only [hk, Submodule.coe_inner, inner_kHat_kHat] at h3
      exact h3.symm
    set S : ℂ := ∑' i : (fun x : Λ ↦ (x : Cn n)) ⁻¹' ball z r,
      ∑' j, B i j * normKernel φ j (i : Λ)
    have h4 : ‖S‖ ≤ s.card := by
      have h5 : S = ∑ i ∈ s, ∑' j, B i j * normKernel φ j i :=
        tsum_preimage_ball_eq_sum hs fun i ↦ ∑' j, B i j * normKernel φ j i
      rw [h5]
      refine (norm_sum_le_of_le s fun i _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_one])
      have h6 := hBG i
      simpa only [hgram] using h6
    rw [h2] at h1
    have h7 : μ ≤ s.card + |ε r| * r ^ Module.finrank ℝ (Cn n) := by
      have h8 := norm_sub_norm_le (μ : ℂ) S
      rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hμ0.le] at h8
      have h9 := mul_le_mul_of_nonneg_right (le_abs_self (ε r)) hrd.le
      linarith
    have h10 : |ε r| * r ^ Module.finrank ℝ (Cn n) ≤ |ε r| / c₁ * μ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₁, mul_assoc, mul_comm (r ^ _)]
      exact mul_le_mul_of_nonneg_left hμ (abs_nonneg _)
    rw [hcard, hmass, ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 hμ0).ne')
      (.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul' hμ0.le, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  have hlim : Tendsto (fun r ↦ ENNReal.ofReal (1 - |ε r| / c₁)) atTop (𝓝 1) := by
    have h1 := ENNReal.tendsto_ofReal ((hε.abs.div_const c₁).const_sub 1)
    rwa [abs_zero, zero_div, sub_zero, ENNReal.ofReal_one] at h1
  exact hlim.liminf_eq.symm.le.trans (liminf_le_liminf hev)

/-- The normalized kernels at the points of an interpolating set are a Riesz sequence. -/
private lemma exists_riesz_bound_of_isInterpolatingSeq (hφ : IsWeight m M φ)
    (h : IsInterpolatingSeq φ 2 Λ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ d : Λ →₀ ℂ, a₀ * ∑ x ∈ d.support, ‖d x‖ ^ 2 ≤
      ‖∑ x ∈ d.support, d x • kHat hφ x‖ ^ 2 := by
  classical
  obtain ⟨K, hK⟩ := exists_interpolation_constant hφ one_le_two h
  set a₀ : ℝ := 1 / ((K : ℝ) ^ 2 + 1) with ha₀
  refine ⟨a₀, by positivity, fun d ↦ ?_⟩
  set k : Λ → Lp ℂ 2 (volume : Measure (Cn n)) := fun x ↦ kHat hφ x with hk
  change a₀ * ∑ x ∈ d.support, ‖d x‖ ^ 2 ≤ ‖∑ x ∈ d.support, d x • k x‖ ^ 2
  set t : ℝ := ∑ x ∈ d.support, ‖d x‖ ^ 2 with ht
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set e : Cn n → ℂ := fun x ↦
    if hx : x ∈ Λ then d ⟨x, hx⟩ * (Real.exp (φ x) : ℂ) else 0 with he
  have hed : (fun x : Λ ↦ wt φ e x) = d := by
    funext x
    simp only [wt, he, dite_eq_left x.property, Subtype.coe_eta]
    rw [mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one,
      mul_one]
  have hnorm : seqNorm φ 2 Λ e ^ 2 = ENNReal.ofReal t := by
    rw [seqNorm_eq_lpNorm_wt, hed, lpNorm, ite_eq_right ENNReal.ofNat_ne_top,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    rw [tsum_eq_sum (s := d.support) fun x hx ↦ by
      rw [Finsupp.notMem_support_iff.1 hx]
      simp, ht, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hfin : seqNorm φ 2 Λ e < ∞ := by
    refine lt_top_iff_ne_top.2 fun htop ↦ ?_
    rw [htop] at hnorm
    simp at hnorm
  obtain ⟨g, hg, hgn, hge⟩ := hK e hfin
  have hmem := memLp_two_of_memFock hφ.continuous hg
  set f : Lp ℂ 2 (volume : Measure (Cn n)) := hmem.toLp _
  have hfg : f =ᵐ[volume] wt φ g := hmem.coeFn_toLp
  have hcoef (x : Λ) : inner ℂ (k x) f = d x := by
    rw [hk, inner_kHat hφ hg hfg, ← congrFun hed x]
    simp only [wt, hge x x.property]
  have hfn : ‖f‖ ^ 2 ≤ (K : ℝ) ^ 2 * t := by
    have h1 : ‖f‖ₑ = fockNorm φ 2 g := by
      rw [fockNorm_eq_eLpNorm_wt hφ.continuous hg.1.continuous, Lp.eNorm_def,
        eLpNorm_congr_ae hfg]
    have h2 := pow_le_pow_left (h1.le.trans hgn) 2
    rw [mul_pow, hnorm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow K.coe_nonneg,
      ← ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    exact h2
  set v := ∑ x ∈ d.support, d x • k x
  have htv : t ≤ ‖v‖ * ‖f‖ := by
    have h1 : inner ℂ v f = (t : ℂ) := by
      rw [sum_inner, ht, ofReal_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [inner_smul_left, hcoef, ofReal_pow, conj_mul']
    have h2 := norm_inner_le_norm (𝕜 := ℂ) v f
    rwa [h1, Complex.norm_real, Real.norm_of_nonneg ht0] at h2
  have h3 : t ^ 2 ≤ ‖v‖ ^ 2 * ((K : ℝ) ^ 2 * t) := by
    refine (pow_le_pow_left₀ ht0 htv 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hfn (sq_nonneg _)
  rw [ha₀, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  rcases ht0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · have h4 : t ≤ ‖v‖ ^ 2 * (K : ℝ) ^ 2 := by
      refine le_of_mul_le_mul_right ?_ h0
      rw [← sq, mul_assoc]
      exact h3
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    linarith

/-- The quadratic form of a localized inverse of the Gram matrix of the normalized kernels, at
the point `w`, is at most `K~(w, w)`. -/
private lemma norm_tsum_normKernel_gram_le (hφ : IsWeight m M φ) {c C : ℝ} (hc : 0 < c)
    (hdec : ∀ z w, ‖normKernel φ z w‖ ≤ C * Real.exp (-c * ‖z - w‖)) {N : ℕ}
    (hN : IsRelSep N fun x : Λ ↦ (x : Cn n)) {W : Cn n → ℝ≥0∞} (hW : amalgamNorm W < ∞)
    {B : Λ → Λ → ℂ} (hB : ∀ i j, ‖B i j‖ₑ ≤ W ((i : Cn n) - j))
    (hGB : ∀ i j : Λ, ∑' l : Λ, inner ℂ (kHat hφ (i : Cn n)) (kHat hφ (l : Cn n)) * B l j =
      @ite ℂ (i = j) (Classical.propDecidable _) 1 0)
    (w : Cn n) :
    ‖∑' q : Λ × Λ, normKernel φ w q.1 * B q.1 q.2 * normKernel φ q.2 w‖ ≤
      (normKernel φ w w).re := by
  set k : Λ → Lp ℂ 2 (volume : Measure (Cn n)) := fun x ↦ kHat hφ x with hk
  have hgram (i j : Λ) : inner ℂ (k i) (k j) = normKernel φ i j := inner_kHat_kHat hφ i j
  have hknorm (i : Λ) : ‖k i‖ ≤ √C := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := (hdec i i).trans_eq (show C * Real.exp (-c * ‖(i : Cn n) - i‖) = C by
      rw [sub_self, norm_zero, mul_zero, Real.exp_zero, mul_one])
    rwa [← hgram, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h1
  have hsum : Summable fun q : Λ × Λ ↦ ‖B q.1 q.2‖ * ‖inner ℂ (k q.2) (kHat hφ w)‖ := by
    obtain ⟨CS, hCS⟩ := exists_tsum_le (Cn n)
    have hθ := amalgamNorm_expEnv_lt_top (n := n) C hc
    have hfin : ∑' q : Λ × Λ, ‖B q.1 q.2‖ₑ * ‖normKernel φ q.2 w‖ₑ ≠ ∞ := by
      have h1 (j : Λ) : ∑' i : Λ, ‖B i j‖ₑ ≤ CS * N * amalgamNorm W :=
        (_root_.tsum_le_tsum fun i ↦ hB i j).trans (hCS W N _ hN j)
      have h2 : ∑' j : Λ, ‖normKernel φ j w‖ₑ ≤
          CS * N * amalgamNorm (expEnv C c : Cn n → ℝ≥0∞) :=
        (_root_.tsum_le_tsum fun j : Λ ↦ enorm_le_expEnv (hdec j w)).trans (hCS _ N _ hN w)
      have h3 : ∑' q : Λ × Λ, ‖B q.1 q.2‖ₑ * ‖normKernel φ q.2 w‖ₑ ≤
          (CS * N * amalgamNorm W) *
            (CS * N * amalgamNorm (expEnv C c : Cn n → ℝ≥0∞)) := by
        rw [_root_.tsum_prod', _root_.tsum_comm]
        refine (_root_.tsum_le_tsum fun j ↦ ?_).trans
          ((ENNReal.tsum_mul_left.le).trans (mul_le_mul_right h2 _))
        dsimp only
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul_left (h1 j) _
      have h4 : (CS : ℝ≥0∞) * N ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top N)
      exact (h3.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top h4.lt_top hW)
        (ENNReal.mul_lt_top h4.lt_top hθ))).ne
    refine (ENNReal.summable_toReal hfin).congr fun q ↦ ?_
    rw [hk, inner_kHat_kHat, ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm]
  have h1 := norm_tsum_gram_inverse_le k B (kHat hφ w) hknorm hsum hGB
  have h2 : ‖kHat hφ w‖ ^ 2 = (normKernel φ w w).re := by
    rw [← inner_kHat_kHat hφ w w, inner_self_eq_norm_sq_to_K]
    norm_cast
  simpa only [hk, inner_kHat_kHat, h2] using h1

/-- **Theorem 2.1 (b).** -/
theorem upperDensity_le_one [NeZero n] (hφ : IsWeight m M φ) (h : IsInterpolatingSeq φ 2 Λ) :
    upperDensity φ Λ ≤ 1 := by
  classical
  have hsep := isSeparated_of_isInterpolatingSeq hφ one_le_two h
  have hrel : IsRelativelySeparated Λ := hsep.isRelativelySeparated
  obtain ⟨c, C, hc, -, hker⟩ := exists_normKernel_bounds n hφ.pos M
  obtain ⟨-, hdec⟩ := hker φ hφ
  obtain ⟨N, hN⟩ := isRelativelySeparated_iff.1 hrel
  obtain ⟨a₀, ha₀0, hriesz⟩ := exists_riesz_bound_of_isInterpolatingSeq hφ h
  obtain ⟨W, hW, hinv⟩ := exists_localized_inverse.{0, 0} (E := Cn n)
    (amalgamNorm_expEnv_lt_top C hc) N ha₀0
  set k : Λ → Lp ℂ 2 (volume : Measure (Cn n)) := fun x ↦ kHat hφ x
  have hgram (i j : Λ) : inner ℂ (k i) (k j) = normKernel φ i j := inner_kHat_kHat hφ i j
  obtain ⟨B, hB, hBh, hGB⟩ := hinv (J := Λ) (fun x ↦ (x : Cn n)) hN k
    (fun i j ↦ by
      rw [hgram]
      exact enorm_le_expEnv (hdec _ _)) hriesz
  -- the diagonal of `B G`
  have hdiagBG (i : Λ) : ∑' j, B i j * normKernel φ j i = 1 := by
    have h1 := congrArg (starRingEnd ℂ) (hGB i i)
    rw [ite_eq_left rfl, map_one, Complex.conj_tsum] at h1
    refine (tsum_congr fun l ↦ ?_).trans h1
    rw [map_mul, hgram, ← normKernel_conj hφ, ← hBh, mul_comm]
  obtain ⟨ε, hε, htr⟩ := exists_trace_sub_le (E := Cn n) (amalgamNorm_expEnv_lt_top C hc) hW N
  obtain ⟨c₁, hc₁, hcount⟩ := exists_count_and_mass hφ hrel
  have hquad := norm_tsum_normKernel_gram_le hφ hc hdec hN hW hB hGB
  have hev : ∀ᶠ r in atTop, ⨆ z, ((Λ ∩ ball z r).encard : ℝ≥0∞) / bergmanMass φ z r ≤
      ENNReal.ofReal (1 + |ε r| / c₁) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    refine iSup_le fun z ↦ ?_
    obtain ⟨s, μ, hs, hcard, hmass, hint, hμ⟩ := hcount z r hr
    have hrd : 0 < r ^ Module.finrank ℝ (Cn n) := pow_pos (one_pos.trans_le hr) _
    have hμ0 : 0 < μ := (mul_pos hc₁ hrd).trans_le hμ
    have h1 := htr (normKernel φ) (continuous_normKernel hφ)
      (fun x w ↦ enorm_le_expEnv (hdec x w)) (integral_normKernel_mul_normKernel hφ)
      (J := Λ) (fun x ↦ (x : Cn n)) hN B hB z r hr
    set S : ℂ := ∑' i : (fun x : Λ ↦ (x : Cn n)) ⁻¹' ball z r,
      ∑' j, B i j * normKernel φ j (i : Λ)
    have h4 : S = s.card := by
      have h5 : S = ∑ i ∈ s, ∑' j, B i j * normKernel φ j i :=
        tsum_preimage_ball_eq_sum hs fun i ↦ ∑' j, B i j * normKernel φ j i
      rw [h5]
      simp only [hdiagBG, Finset.sum_const, nsmul_one]
    have h6 : ‖∫ w in ball z r, ∑' q : Λ × Λ, normKernel φ w q.1 * B q.1 q.2 *
        normKernel φ q.2 w‖ ≤ μ := by
      have hint' : IntegrableOn (fun w ↦ (normKernel φ w w).re) (ball z r) volume :=
        ((continuous_re.comp ((continuous_normKernel hφ).comp
          (continuous_id.prodMk continuous_id))).continuousOn.integrableOn_compact
            (isCompact_closedBall z r)).mono_set ball_subset_closedBall
      refine (norm_integral_le_of_norm_le hint' (.of_forall hquad)).trans_eq ?_
      have h7 := integral_re (𝕜 := ℂ) (μ := volume.restrict (ball z r))
        (f := fun w ↦ normKernel φ w w)
        (((continuous_normKernel hφ).comp
          (continuous_id.prodMk continuous_id)).continuousOn.integrableOn_compact
            (isCompact_closedBall z r) |>.mono_set ball_subset_closedBall)
      rw [hint] at h7
      simpa using h7
    have h7 : (s.card : ℝ) ≤ μ + |ε r| * r ^ Module.finrank ℝ (Cn n) := by
      have h8 := norm_sub_norm_le S (∫ w in ball z r, ∑' q : Λ × Λ,
        normKernel φ w q.1 * B q.1 q.2 * normKernel φ q.2 w)
      have h9 := mul_le_mul_of_nonneg_right (le_abs_self (ε r)) hrd.le
      have h10 : ‖S‖ = s.card := by rw [h4, Complex.norm_natCast]
      linarith
    have h10 : |ε r| * r ^ Module.finrank ℝ (Cn n) ≤ |ε r| / c₁ * μ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₁, mul_assoc, mul_comm (r ^ _)]
      exact mul_le_mul_of_nonneg_left hμ (abs_nonneg _)
    rw [hcard, hmass]
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ENNReal.ofReal_mul' hμ0.le, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  have hlim : Tendsto (fun r ↦ ENNReal.ofReal (1 + |ε r| / c₁)) atTop (𝓝 1) := by
    have h1 := ENNReal.tendsto_ofReal ((hε.abs.div_const c₁).const_add 1)
    rwa [abs_zero, zero_div, add_zero, ENNReal.ofReal_one] at h1
  exact (limsup_le_limsup hev).trans hlim.limsup_eq.le

/-- **Corollary 2.3.** -/
theorem isRelativelyDense_of_isSamplingSeq (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : IsSamplingSeq φ p Λ) : IsRelativelyDense Λ := by
  -- it suffices to treat `p = ∞`
  have htop : IsSamplingSeq φ ∞ Λ := by
    by_cases hp' : p = ∞
    · exact hp' ▸ h
    · exact isSamplingSeq_of_isSamplingSeq hφ hp le_top (fun h' ↦ absurd h' hp') h
  obtain ⟨c, C, hc, hC, hker⟩ := exists_normKernel_bounds n hφ.pos M
  obtain ⟨hdiag, hdec⟩ := hker φ hφ
  obtain ⟨K, hK⟩ := htop
  have hlim : Tendsto (fun R : ℝ ↦ (K : ℝ) * (C * Real.exp (-c * R))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ Real.exp (-c * R)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc)).2
        tendsto_id)
    simpa using (h1.const_mul C).const_mul (K : ℝ)
  obtain ⟨R, hR, hR0⟩ := ((hlim.eventually_lt_const hc).and (eventually_gt_atTop 0)).exists
  refine ⟨R, hR0, fun x ↦ ?_⟩
  by_contra! hfar
  have hf := memFock_kfun hφ (le_top : (1 : ℝ≥0∞) ≤ ∞) x
  have h1 : ENNReal.ofReal c ≤ fockNorm φ ∞ (kfun φ x) := by
    rw [fockNorm, ite_eq_left rfl]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_iSup (fun z ↦
      ENNReal.ofReal (‖kfun φ x z‖ * Real.exp (-φ z))) x)
    rw [← norm_wt, wt_kfun]
    exact (hdiag x).trans (re_le_norm _)
  have h2 : seqNorm φ ∞ Λ (kfun φ x) ≤ ENNReal.ofReal (C * Real.exp (-c * R)) := by
    rw [seqNorm, ite_eq_left rfl]
    refine iSup₂_le fun a ha ↦ ENNReal.ofReal_le_ofReal ?_
    rw [← norm_wt, wt_kfun]
    refine (hdec a x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le)
    have h3 := hfar a ha
    rw [dist_comm, dist_eq_norm] at h3
    exact mul_le_mul_of_nonpos_left h3 (neg_nonpos.2 hc.le)
  have h3 := h1.trans ((hK _ hf).1.trans (mul_le_mul_right h2 _))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  exact absurd (h3.trans_lt hR) (lt_irrefl _)

end SD
