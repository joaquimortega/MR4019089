/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.WeakLimits.Tools

/-!
# Sampling under weak limits

The main step of Proposition 5.1: the envelope inequality of a sampling set passes to weak limits
of translated sets and weights.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ} {m M : ℝ}

/-- A sampling set for `A^∞_ψ` is a uniqueness set. -/
theorem isUniquenessSet_of_isSamplingSeq {ψ : Cn n → ℝ} {Γ : Set (Cn n)}
    (h : IsSamplingSeq ψ ∞ Γ) : IsUniquenessSet ψ Γ := by
  obtain ⟨C, hC⟩ := h
  intro f hf h0
  have hs : seqNorm ψ ∞ Γ f = 0 := by
    rw [seqNorm, ite_eq_left rfl]
    simp +contextual [h0]
  have h1 := (hC f hf).1
  rw [hs, mul_zero, nonpos_iff_eq_zero, fockNorm, ite_eq_left rfl, ENNReal.iSup_eq_zero] at h1
  funext z
  have h2 := ENNReal.ofReal_eq_zero.1 (h1 z)
  have h3 : ‖f z‖ ≤ 0 := nonpos_of_mul_nonpos_left h2 (Real.exp_pos _)
  exact norm_le_zero_iff.1 h3

/-- The envelope inequality is invariant under translations and changes of gauge. -/
private theorem envelope_translate {φ : Cn n → ℝ} {Λ : Set (Cn n)} {W : Cn n → ℝ≥0∞}
    (henv : ∀ f, MemFock φ ∞ f → ∀ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
      ∑' a : Λ, W (a - z) * ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)))
    (ζ : Cn n) {H : Cn n → ℂ} (hH : Differentiable ℂ H) (F : Cn n → ℂ)
    (hF : MemFock (fun w ↦ φ (w - ζ) + (H w).re) ∞ F) (z : Cn n) :
    ENNReal.ofReal (‖F z‖ * Real.exp (-(φ (z - ζ) + (H z).re))) ≤
      ∑' a : Λ, W ((a : Cn n) + ζ - z) *
        ENNReal.ofReal (‖F (a + ζ)‖ * Real.exp (-(φ (a + ζ - ζ) + (H (a + ζ)).re))) := by
  obtain ⟨f, hf, rfl⟩ := exists_eq_exp_mul_comp_sub ζ hH hF.1
  rw [memFock_exp_mul_comp_sub_iff φ ∞ ζ hH hf] at hF
  have e : ∀ w, ‖cexp (H w) * f (w - ζ)‖ * Real.exp (-(φ (w - ζ) + (H w).re)) =
      ‖f (w - ζ)‖ * Real.exp (-φ (w - ζ)) := fun w ↦ by
    rw [norm_mul, Complex.norm_exp, neg_add, Real.exp_add, Real.exp_neg (H w).re]
    field_simp
  simp only [e]
  simp only [add_sub_cancel_right]
  refine (henv f hF (z - ζ)).trans_eq (tsum_congr fun a ↦ ?_)
  rw [show (a : Cn n) - (z - ζ) = a + ζ - z by abel]

/-- The sum over a relatively separated family of bounds that are attached to the finitely many
points of `T ⊆ Γ` nearby is at most the sum over `Γ`, up to a small error. -/
private theorem tsum_near_le {J : Type} {N : ℕ} {x : J → Cn n} (hx : IsRelSep N x)
    {Γ : Set (Cn n)} (T : Finset (Cn n)) (hTΓ : ∀ γ ∈ T, γ ∈ Γ) (w V : Cn n → ℝ≥0∞)
    {Cw κ η : ℝ≥0∞} (hw : ∀ γ, w γ ≤ Cw) (hκ : (T.card : ℝ≥0∞) * N * Cw * κ ≤ η) :
    ∑' a, ∑ γ ∈ T, (ball γ 1).indicator (fun _ ↦ w γ * (V γ + κ)) (x a) ≤
      (∑' γ : Γ, (N : ℝ≥0∞) * w γ * V γ) + η := by
  rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  have h1 : ∀ γ ∈ T, ∑' a, (ball γ 1).indicator (fun _ ↦ w γ * (V γ + κ)) (x a) ≤
      (N : ℝ≥0∞) * w γ * V γ + (N : ℝ≥0∞) * Cw * κ := by
    intro γ _
    have h2 : (fun a ↦ (ball γ 1).indicator (fun _ ↦ w γ * (V γ + κ)) (x a)) =
        (x ⁻¹' ball γ 1).indicator fun _ ↦ w γ * (V γ + κ) := by
      funext a
      classical
      simp only [Set.indicator_apply, mem_preimage]
    rw [h2, ← tsum_subtype, ENNReal.tsum_set_const]
    have h3 : ((x ⁻¹' ball γ 1).encard : ℝ≥0∞) ≤ N := by
      exact_mod_cast hx γ
    refine (mul_le_mul' h3 le_rfl).trans ?_
    rw [← mul_assoc, mul_add]
    exact add_le_add le_rfl (mul_le_mul' (mul_le_mul' le_rfl (hw _)) le_rfl)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine add_le_add ?_ ?_
  · classical
    rw [← Finset.sum_subtype_of_mem (fun γ ↦ (N : ℝ≥0∞) * w γ * V γ) hTΓ]
    exact sum_le_tsum _
  · rw [← mul_assoc, ← mul_assoc]
    exact hκ

/-- Two functions that are close in the weighted norm at a point have close weighted values. -/
private theorem norm_mul_exp_le_add {f g : ℂ} {w E : ℝ} (h : ‖f - g‖ * Real.exp (-w) ≤ E) :
    ‖f‖ * Real.exp (-w) ≤ ‖g‖ * Real.exp (-w) + E ∧
      ‖g‖ * Real.exp (-w) ≤ ‖f‖ * Real.exp (-w) + E := by
  constructor
  · have h2 := mul_le_mul_of_nonneg_right (norm_le_norm_add_norm_sub' f g) (Real.exp_pos (-w)).le
    rw [add_mul] at h2
    linarith
  · have h2 := mul_le_mul_of_nonneg_right (norm_le_norm_add_norm_sub f g) (Real.exp_pos (-w)).le
    rw [add_mul] at h2
    linarith

/-- The bound of one term of the envelope inequality: a point far from the origin contributes to
the tail, a point near the origin to the sum over the points of `T` close to it. -/
private theorem envelope_term_le (W : Cn n → ℝ≥0∞) (T : Finset (Cn n)) (V : Cn n → ℝ≥0∞)
    {κ : ℝ≥0∞} {z y : Cn n} {R G E B : ℝ} (hB : G ≤ B)
    (h : ‖y‖ < R / 2 → ∃ γ ∈ T, dist y γ < 1 ∧
      ENNReal.ofReal G ≤ V γ + κ + ENNReal.ofReal E) :
    W (y - z) * ENNReal.ofReal G ≤
      (∑ γ ∈ T, (ball γ 1).indicator (fun _ ↦ sup1 W (γ - z) * (V γ + κ)) y) +
        ENNReal.ofReal E * W (y - z) +
        ENNReal.ofReal B * {u : Cn n | R / 2 ≤ ‖u‖}.indicator (fun u ↦ W (u - z)) y := by
  by_cases ha : ‖y‖ < R / 2
  swap
  · rw [indicator_of_mem (show y ∈ {u : Cn n | R / 2 ≤ ‖u‖} from not_lt.1 ha)]
    refine le_trans ?_ le_add_self
    rw [mul_comm (ENNReal.ofReal _)]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hB)
  obtain ⟨γ, hγ, hyγ, hG⟩ := h ha
  have hW1 : W (y - z) ≤ sup1 W (γ - z) := by
    refine le_sup1_of_mem_ball W ?_
    rwa [mem_ball, dist_sub_right]
  refine le_trans ?_ le_self_add
  refine (mul_le_mul' le_rfl hG).trans ?_
  rw [mul_add, mul_comm (ENNReal.ofReal E)]
  refine add_le_add ?_ le_rfl
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) hγ)
  rw [indicator_of_mem (show y ∈ ball γ 1 from hyγ)]
  exact mul_le_mul' hW1 le_rfl

/-- `S (e^σ - 1)` is small for small `σ`. -/
private theorem exists_mul_exp_sub_one_le (S : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ S * (Real.exp σ - 1) ≤ ε := by
  have h0 : Tendsto (fun t : ℝ ↦ S * (Real.exp t - 1)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ ↦ S * (Real.exp t - 1) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨σ, h1, h2⟩ := ((h0.eventually (ge_mem_nhds hε)).and (Ioo_mem_nhdsGT one_pos)).exists
  exact ⟨σ, h2.1, h2.2.le, h1⟩

/-- The right-hand side of the envelope inequality: the points far from the origin give the tail,
the points near it are compared with the points of the limit set. -/
private theorem tsum_envelope_le {J : Type} {N : ℕ} {x : J → Cn n} (hx : IsRelSep N x)
    {Γ : Set (Cn n)} (T : Finset (Cn n)) (hTΓ : ∀ γ ∈ T, γ ∈ Γ) {W : Cn n → ℝ≥0∞}
    {Cw : ℝ≥0} (hW : ∀ u, sup1 W u ≤ Cw) {κ η B : ℝ≥0∞} {z : Cn n} {R E Gm : ℝ}
    {V : Cn n → ℝ} {G : J → ℝ} (hκ : (T.card : ℝ≥0∞) * N * Cw * κ ≤ η)
    (hB : ∑' a, W (x a - z) ≤ B)
    (htail : ENNReal.ofReal Gm *
      ∑' a, {u : Cn n | R / 2 ≤ ‖u‖}.indicator (fun u ↦ W (u - z)) (x a) ≤ η)
    (hG : ∀ a, G a ≤ Gm) (hnear : ∀ a, ‖x a‖ < R / 2 → ∃ γ ∈ T, dist (x a) γ < 1 ∧
      ENNReal.ofReal (G a) ≤ ENNReal.ofReal (V γ) + κ + ENNReal.ofReal E) :
    ∑' a, W (x a - z) * ENNReal.ofReal (G a) ≤
      (∑' γ : Γ, (N : ℝ≥0∞) * sup1 W (γ - z) * ENNReal.ofReal (V γ)) + η +
        ENNReal.ofReal E * B + η := by
  refine (tsum_le_tsum fun a ↦ envelope_term_le W T (fun γ ↦ ENNReal.ofReal (V γ)) (hG a)
    (hnear a)).trans ?_
  rw [tsum_add, tsum_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact tsum_near_le hx T hTΓ (fun γ ↦ sup1 W (γ - z)) (fun γ ↦ ENNReal.ofReal (V γ))
      (fun γ ↦ hW _) hκ
  · rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl hB
  · rw [ENNReal.tsum_mul_left]
    exact htail

/-- `A e^{-cR} D` is small for large `R`. -/
private theorem eventually_ofReal_exp_mul_le (A : ℝ) {c : ℝ} (hc : 0 < c) {D η : ℝ≥0∞}
    (hD : D ≠ ∞) (hη : η ≠ 0) : ∀ᶠ R in atTop, ENNReal.ofReal (A * Real.exp (-c * R)) * D ≤ η := by
  have h0 : Tendsto (fun R : ℝ ↦ A * Real.exp (-c * R)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_neg_of_pos hc))).const_mul A
    simpa using this
  have h1 := ENNReal.Tendsto.mul_const (b := D) (ENNReal.tendsto_ofReal h0) (Or.inr hD)
  rw [ENNReal.ofReal_zero, zero_mul] at h1
  exact h1.eventually (ge_mem_nhds (pos_iff_ne_zero.2 hη))

/-- A uniform modulus of continuity at finitely many points. -/
private theorem exists_modulus_le (T : Finset (Cn n)) {V : Cn n → ℝ} (hV : Continuous V) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ γ ∈ T, ∀ x, dist x γ < δ → V x ≤ V γ + ε := by
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ γ ∈ T, ∀ x, dist x γ < δ → V x ≤ V γ + ε := by
    refine T.eventually_all.2 fun γ _ ↦ ?_
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hV.continuousAt (x := γ)) ε hε
    filter_upwards [Ioo_mem_nhdsGT hδ] with d hd x hx
    have := h (hx.trans hd.2)
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).2]
  obtain ⟨δ, hδT, hδ0, hδ1⟩ := (hδ.and (Ioo_mem_nhdsGT one_pos)).exists
  exact ⟨δ, hδ0, hδ1, hδT⟩

/-- The value of an approximation `G` of `V e^σ` at a point `y` near the origin that is close to
`Γ` is controlled by the value of `V` at a point of `T` close to `y`. -/
private theorem exists_near_value {Γ : Set (Cn n)} {T : Finset (Cn n)} {R : ℝ}
    (hT : ∀ γ ∈ Γ, ‖γ‖ ≤ R / 2 + 1 → γ ∈ T) {y : Cn n} (hy : ‖y‖ < R / 2) {δ : ℝ} (hδ : δ < 1)
    (hyΓ : y ∈ thickening δ Γ) {V : Cn n → ℝ} {κ' : ℝ}
    (hV : ∀ γ ∈ T, ∀ x, dist x γ < δ → V x ≤ V γ + κ' / 2) {S σ : ℝ} (hσ0 : 0 ≤ σ)
    (hS : V y ≤ S) (hσ : S * (Real.exp σ - 1) ≤ κ' / 2) {G a E : ℝ} (hG : G ≤ a + E)
    (ha : a ≤ V y * Real.exp σ) {κ : ℝ≥0∞} (hκ : ENNReal.ofReal κ' ≤ κ) :
    ∃ γ ∈ T, dist y γ < 1 ∧
      ENNReal.ofReal G ≤ ENNReal.ofReal (V γ) + κ + ENNReal.ofReal E := by
  obtain ⟨γ, hγ, hyγ⟩ := mem_thickening_iff.1 hyΓ
  have hγT : γ ∈ T := by
    refine hT γ hγ ?_
    have := norm_le_norm_add_norm_sub y γ
    rw [← dist_eq_norm] at this
    linarith
  have h1 : G ≤ V γ + κ' + E := by
    have h4 := hV γ hγT y hyγ
    have h5 : V y * Real.exp σ ≤ V y + κ' / 2 := by
      have h6 : V y * (Real.exp σ - 1) ≤ S * (Real.exp σ - 1) :=
        mul_le_mul_of_nonneg_right hS (sub_nonneg.2 (Real.one_le_exp hσ0))
      linarith
    linarith
  refine ⟨γ, hγT, hyγ.trans hδ, (ENNReal.ofReal_le_ofReal h1).trans ?_⟩
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl hκ)

/-- The envelope inequality passes to the limit of the translated weights and sets. -/
private theorem envelope_of_weakConv {ψs : ℕ → Cn n → ℝ} {ψ : Cn n → ℝ}
    (hψw : ∀ j, IsWeight m M (ψs j)) (hψ : IsWeight m M ψ)
    (hlim : TendstoLocallyUniformly ψs ψ atTop) {Λ Γ : Set (Cn n)}
    (hΓ : IsRelativelySeparated Γ) {N : ℕ} (hΛsep : IsRelSep N ((↑) : Λ → Cn n))
    {ζ : ℕ → Cn n} (hconv : WeakConv (fun j ↦ (fun a ↦ a + ζ j) '' Λ) Γ) {W : Cn n → ℝ≥0∞}
    (hW : amalgamNorm W < ∞)
    (henvj : ∀ j (F : Cn n → ℂ), MemFock (ψs j) ∞ F → ∀ z,
      ENNReal.ofReal (‖F z‖ * Real.exp (-ψs j z)) ≤ ∑' a : Λ, W ((a : Cn n) + ζ j - z) *
        ENNReal.ofReal (‖F (a + ζ j)‖ * Real.exp (-ψs j (a + ζ j))))
    (f : Cn n → ℂ) (hf : MemFock ψ ∞ f) (z : Cn n) :
    ENNReal.ofReal (‖f z‖ * Real.exp (-ψ z)) ≤
      ∑' a : Γ, (N : ℝ≥0∞) * sup1 W (a - z) *
        ENNReal.ofReal (‖f a‖ * Real.exp (-ψ a)) := by
  obtain ⟨S, hS0, hS⟩ := exists_le_of_memFock_top hf
  obtain ⟨c, C, hc, -, htr⟩ := exists_truncation n hψ.pos M
  obtain ⟨Cw, hCw⟩ := exists_forall_le_of_amalgamNorm_lt_top hW
  have hsup : ∀ u, sup1 W u ≤ Cw := fun u ↦ iSup₂_le fun y _ ↦ hCw y
  obtain ⟨C₀, hC₀⟩ := exists_tsum_le (Cn n)
  set B : ℝ≥0∞ := C₀ * N * amalgamNorm W
  have hBtop : B ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top N)) hW.ne
  set S' : ℝ := S * Real.exp 1
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  set η' : ℝ≥0∞ := (η : ℝ≥0∞) / 3 with hη'
  have hη'0 : η' ≠ 0 := by
    rw [hη']
    exact ENNReal.div_ne_zero.2 ⟨ENNReal.coe_ne_zero.2 hη.ne', ENNReal.ofNat_ne_top⟩
  have hCS : ENNReal.ofReal (C * S') ≠ ∞ := ENNReal.ofReal_ne_top
  have htail0 : η' / (ENNReal.ofReal (C * S') + 1) ≠ 0 :=
    ENNReal.div_ne_zero.2 ⟨hη'0, ENNReal.add_ne_top.2 ⟨hCS, ENNReal.one_ne_top⟩⟩
  obtain ⟨r₀, hr₀⟩ := exists_tsum_tail_le hW N z htail0
  have hsmall := eventually_ofReal_exp_mul_le (C * S') hc
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hBtop⟩) hη'0
  obtain ⟨R, hRs, hR4, hRz, hRr⟩ := (hsmall.and ((eventually_ge_atTop 4).and
    ((eventually_gt_atTop (2 * ‖z‖)).and (eventually_ge_atTop (2 * r₀))))).exists
  set E : ℝ := C * S' * Real.exp (-c * R)
  have hfin : (Γ ∩ closedBall 0 (R / 2 + 1)).Finite := by
    obtain ⟨N', hN'⟩ := hΓ.exists_encard_inter_closedBall_le (R / 2 + 1)
    exact finite_of_encard_le_coe (hN' 0)
  set T := hfin.toFinset
  set Vg : Cn n → ℝ := fun x ↦ ‖f x‖ * Real.exp (-ψ x) with hVg
  have hVgc : Continuous Vg :=
    hf.1.continuous.norm.mul (Real.continuous_exp.comp hψ.continuous.neg)
  set κ : ℝ≥0∞ := η' / (T.card * N * Cw + 1) with hκ
  have hκtop : (T.card : ℝ≥0∞) * N * Cw + 1 ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.natCast_ne_top N)) ENNReal.coe_ne_top, ENNReal.one_ne_top⟩
  have hκ0 : κ ≠ 0 := ENNReal.div_ne_zero.2 ⟨hη'0, hκtop⟩
  have hκT : (T.card : ℝ≥0∞) * N * Cw * κ ≤ η' := by
    refine le_trans (mul_le_mul'
      (show (T.card : ℝ≥0∞) * N * Cw ≤ T.card * N * Cw + 1 from le_self_add) le_rfl) ?_
    rw [hκ, ENNReal.mul_div_cancel (by positivity) hκtop]
  obtain ⟨κ', hκ'0, hκ'⟩ : ∃ κ' : ℝ, 0 < κ' ∧ ENNReal.ofReal κ' ≤ κ := by
    obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hκ0)
    exact ⟨r, by exact_mod_cast hr0, by rw [ENNReal.ofReal_coe_nnreal]; exact hr.le⟩
  -- the moduli of continuity at the points of `T` and the closeness of the weights
  obtain ⟨δ, hδ0, hδ1, hδT⟩ := exists_modulus_le T hVgc (half_pos hκ'0)
  obtain ⟨σ, hσ0, hσ1, hσ⟩ := exists_mul_exp_sub_one_le S (half_pos hκ'0)
  have hunif : ∀ᶠ j in atTop, ∀ x ∈ closedBall (0 : Cn n) R, |ψs j x - ψ x| ≤ σ := by
    have := (tendstoLocallyUniformly_iff_forall_isCompact.1 hlim) _
      (isCompact_closedBall (0 : Cn n) R)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 this σ hσ0] with j hj x hx
    rw [abs_sub_comm, ← Real.dist_eq]
    exact (hj x hx).le
  have hbound : ∀ᶠ j in atTop, ENNReal.ofReal (‖f z‖ * Real.exp (-ψs j z)) ≤
      (∑' a : Γ, (N : ℝ≥0∞) * sup1 W (a - z) *
        ENNReal.ofReal (‖f a‖ * Real.exp (-ψ a))) + η := by
    filter_upwards [hunif, hconv R δ (by linarith) hδ0] with j hj hjc
    have hcmp : ∀ x ∈ closedBall (0 : Cn n) R,
        ‖f x‖ * Real.exp (-ψs j x) ≤ Vg x * Real.exp σ := fun x hx ↦ by
      rw [hVg]
      dsimp only
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      linarith [(abs_le.1 (hj x hx)).1]
    have hfS : ∀ x ∈ ball (0 : Cn n) R, ‖f x‖ * Real.exp (-ψs j x) ≤ S' := fun x hx ↦
      (hcmp x (ball_subset_closedBall hx)).trans
        (mul_le_mul (hS x) (Real.exp_le_exp.2 hσ1) (Real.exp_pos _).le hS0)
    obtain ⟨g, hg, hgb, hgf⟩ := htr (ψs j) (hψw j) f hf.1 R S' hR4 hfS
    have htri := fun x (hx : ‖x‖ ≤ R / 2) ↦ norm_mul_exp_le_add (w := ψs j x) (hgf x hx)
    set x : Λ → Cn n := fun a ↦ (a : Cn n) + ζ j
    have hxsep : IsRelSep N x := by
      have := hΛsep.sub_right (-ζ j)
      simpa only [sub_neg_eq_add] using this
    have hnear : ∀ a : Λ, ‖x a‖ < R / 2 → ∃ γ ∈ T, dist (x a) γ < 1 ∧
        ENNReal.ofReal (‖g (x a)‖ * Real.exp (-ψs j (x a))) ≤
          ENNReal.ofReal (Vg γ) + κ + ENNReal.ofReal E := by
      intro a ha
      refine exists_near_value (R := R) (fun γ hγ h ↦ hfin.mem_toFinset.2
        ⟨hγ, mem_closedBall_zero_iff.2 h⟩) ha hδ1 (hjc.2 ⟨mem_image_of_mem _ a.property,
        mem_ball_zero_iff.2 (show ‖x a‖ < R by linarith)⟩) hδT hσ0.le (hS _) hσ
        (htri (x a) ha.le).2 (hcmp (x a) (mem_closedBall_zero_iff.2 (by linarith))) hκ'
    have hgmem : MemFock (ψs j) ∞ g := (memFock_top_of_le hg hgb).1
    have hmain : ENNReal.ofReal (‖g z‖ * Real.exp (-ψs j z)) ≤
        ((∑' a : Γ, (N : ℝ≥0∞) * sup1 W (a - z) * ENNReal.ofReal (Vg a)) + η') +
          ENNReal.ofReal E * B + η' := by
      refine (henvj j g hgmem z).trans (tsum_envelope_le hxsep T
        (fun γ hγ ↦ (hfin.mem_toFinset.1 hγ).1) hsup hκT (hC₀ W N x hxsep z) ?_
        (fun a ↦ hgb (x a)) hnear)
      refine (mul_le_mul'
        (show ENNReal.ofReal (C * S') ≤ ENNReal.ofReal (C * S') + 1 from le_self_add)
        (hr₀ (R / 2) (by linarith) x hxsep)).trans ?_
      rw [ENNReal.mul_div_cancel (by positivity)
        (ENNReal.add_ne_top.2 ⟨hCS, ENNReal.one_ne_top⟩)]
    have hfz := (htri z (by linarith)).1
    refine (ENNReal.ofReal_le_ofReal hfz).trans (ENNReal.ofReal_add_le.trans ?_)
    refine (add_le_add hmain le_rfl).trans ?_
    have h3 : (η : ℝ≥0∞) = η' + η' + η' := by rw [hη', ENNReal.add_thirds]
    have h4 : ENNReal.ofReal E * B + ENNReal.ofReal E ≤ η' := by
      rw [← mul_add_one, add_comm B]
      exact hRs
    set Sg := ∑' a : Γ, (N : ℝ≥0∞) * sup1 W (a - z) * ENNReal.ofReal (Vg a)
    calc Sg + η' + ENNReal.ofReal E * B + η' + ENNReal.ofReal E
        = Sg + (η' + (ENNReal.ofReal E * B + ENNReal.ofReal E) + η') := by ring
      _ ≤ Sg + (η' + η' + η') := by gcongr
      _ = Sg + η := by rw [h3]
  refine le_of_tendsto (ENNReal.tendsto_ofReal ?_) hbound
  refine Tendsto.const_mul _ (Real.continuous_exp.continuousAt.tendsto.comp ?_)
  exact ((tendstoLocallyUniformlyOn_univ.2 hlim).tendsto_at (mem_univ z)).neg

/-- Sampling for a relatively separated set and `p = ∞` passes to weak limits of translates, for
all exponents. -/
theorem isSamplingSeq_of_weakConv {φ ψ : Cn n → ℝ} (hφ : IsWeight m M φ)
    {Λ Γ : Set (Cn n)} (hΛ : IsRelativelySeparated Λ) (h : IsSamplingSeq φ ∞ Λ) {ζ : ℕ → Cn n}
    {H : ℕ → Cn n → ℂ} (hH : ∀ j, Differentiable ℂ (H j))
    (hlim : TendstoLocallyUniformly (fun j z ↦ φ (z - ζ j) + (H j z).re) ψ atTop)
    (hconv : WeakConv (fun j ↦ (fun a ↦ a + ζ j) '' Λ) Γ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsSamplingSeq ψ p Γ := by
  set ψs : ℕ → Cn n → ℝ := fun j z ↦ φ (z - ζ j) + (H j z).re
  have hψw : ∀ j, IsWeight m M (ψs j) := fun j ↦ IsWeight_translate hφ (ζ j) (hH j)
  have hψ : IsWeight m M ψ := isWeight_of_tendsto hψw hlim
  obtain ⟨N, hN⟩ := id hΛ
  have hNj : ∀ j x, (((fun a ↦ a + ζ j) '' Λ) ∩ ball x 1).encard ≤ N := by
    intro j x
    rw [← image_inter_preimage]
    refine (encard_image_le _ _).trans ?_
    have : (fun a ↦ a + ζ j) ⁻¹' ball x 1 = ball (x - ζ j) 1 := by
      ext a
      simp only [mem_preimage, mem_ball, dist_eq_norm]
      rw [show a + ζ j - x = a - (x - ζ j) by abel]
    rw [this]
    exact hN _
  have hΓN : ∀ x, (Γ ∩ ball x 1).encard ≤ N := hconv.encard_le hNj
  have hΓ : IsRelativelySeparated Γ := ⟨N, hΓN⟩
  have hΛsep : IsRelSep N ((↑) : Λ → Cn n) := isRelSep_coe hN
  obtain ⟨W, hW, henv⟩ := exists_envelope_of_isSamplingSeq hφ hΛ h
  -- the envelope inequality for the translated weights
  have henvj := fun j ↦ envelope_translate (φ := φ) (Λ := Λ) (W := W) henv (ζ j) (hH j)
  -- the local suprema of the envelope
  have hΘ : amalgamNorm (fun u ↦ (N : ℝ≥0∞) * sup1 W u) < ∞ := by
    obtain ⟨C, hC⟩ := exists_amalgamNorm_sup1_le (Cn n)
    rw [amalgamNorm_const_mul]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top N)
      ((hC W).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hW))
  exact isSamplingSeq_of_envelope hψ hΓ hΘ
    (envelope_of_weakConv hψw hψ hlim hΓ hΛsep hconv hW henvj) hp

end SD
