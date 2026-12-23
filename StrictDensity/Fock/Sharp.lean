/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.WeakLimits
public import StrictDensity.Abstract.Fekete

/-!
# Sharpness of the density conditions

Theorem 1.1: sets which are almost sampling and interpolating, from weak limits of Fekete points.

## Implementation notes

The Fekete set `Λ` of `V²_φ` (Theorem 7.6) is interpolating for `(1 + ε) φ` and sampling for
`(1 - ε) φ`: multiply the Lagrange functions, respectively the function to be estimated, by the
normalized kernel of the weight `ε φ`. For formula (7) the set is built for the rescaled weights
`φ / (1 ∓ ε)`, and Proposition 4.2 compares the Bergman masses of `φ` and `t φ` for `t` close
to `1`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

variable {m M : ℝ} {φ : Cn n → ℝ}

/-- The Fekete set of `A²_φ`: Lagrange functions bounded by `1`, and the sampling inequality from
`A¹_φ` to `A^∞_φ` with constant `1`. -/
private lemma exists_fekete_fock (hφ : IsWeight m M φ) :
    ∃ (Λ : Set (Cn n)) (h : Λ → Cn n → ℂ), IsSeparated Λ ∧ (∀ a, Differentiable ℂ (h a)) ∧
      (∀ a z, ‖h a z‖ * Real.exp (-φ z) ≤ 1) ∧
      (open scoped Classical in
        ∀ a b : Λ, h a b = if a = b then (Real.exp (φ a) : ℂ) else 0) ∧
      ∀ g, MemFock φ 1 g → ∀ z, ENNReal.ofReal (‖g z‖ * Real.exp (-φ z)) ≤
        ∑' a : Λ, ENNReal.ofReal (‖g a‖ * Real.exp (-φ a)) := by
  obtain ⟨Γ, Θ, F, hL, hu, hr⟩ := exists_isLocalizedFrame hφ
  obtain ⟨Θ', G, K, hK, -⟩ := hL.exists_isLocFrame
  obtain ⟨Λ, l, hsep, hl, hl1, hlag, hsam⟩ := hK.exists_fekete_set hu
  have hmem (a : Λ) : ∃ g, MemFock φ ∞ g ∧ l a = fun z ↦ g z * (Real.exp (-φ z) : ℂ) := by
    have := hl a
    rwa [hr ∞ le_top] at this
  choose h hh hlh using hmem
  have hsup (g : Cn n → ℂ) (hg : Differentiable ℂ g) (z : Cn n) :
      ENNReal.ofReal (‖g z‖ * Real.exp (-φ z)) ≤
        eLpNorm (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) ∞ volume := by
    rw [← fockNorm_eq_eLpNorm hφ.continuous hg.continuous, fockNorm, ite_eq_left rfl]
    exact le_iSup (fun z ↦ ENNReal.ofReal (‖g z‖ * Real.exp (-φ z))) z
  refine ⟨Λ, h, hsep, fun a ↦ (hh a).1, fun a z ↦ ?_, fun a b ↦ ?_, fun g hg z ↦ ?_⟩
  · have := hsup (h a) (hh a).1 z
    rw [← hlh a, hl1 a, ENNReal.ofReal_le_one] at this
    exact this
  · have h1 := (congrFun (hlh a) b).symm.trans (hlag a b)
    have h2 : (Real.exp (-φ b) : ℂ) * (Real.exp (φ b) : ℂ) = 1 := by
      rw [← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one]
    have h3 : h a b = h a b * (Real.exp (-φ b) : ℂ) * (Real.exp (φ b) : ℂ) := by
      rw [mul_assoc, h2, mul_one]
    rw [h3, h1]
    split_ifs with hab
    · rw [hab, one_mul]
    · rw [zero_mul]
  · have hG : (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) ∈ rangeSpace F 1 := by
      rw [hr 1 le_rfl]
      exact ⟨g, hg, rfl⟩
    refine (hsup g hg.1 z).trans ((hsam _ hG).trans_eq (tsum_congr fun a ↦ ?_))
    rw [← ofReal_norm, norm_mul_ofReal_exp]

/-- An entire function with exponential decay of `|g| e^{-φ}` belongs to `A¹_φ`. -/
private lemma memFock_one_of_le_exp (hφ : Continuous φ) {g : Cn n → ℂ} (hg : Differentiable ℂ g)
    {A c : ℝ} (hc : 0 < c) (w : Cn n)
    (h : ∀ z, ‖g z‖ * Real.exp (-φ z) ≤ A * Real.exp (-c * ‖z - w‖)) : MemFock φ 1 g := by
  refine ⟨hg, ?_⟩
  have he : Integrable fun z : Cn n ↦ A * Real.exp (-c * ‖z - w‖) := by
    simpa only [neg_mul] using
      ((TauCeti.integrable_exp_neg_mul_norm (volume : Measure (Cn n)) hc).comp_sub_right
        w).const_mul A
  rw [fockNorm_eq_eLpNorm hφ hg.continuous]
  refine (memLp_one_iff_integrable.2 (he.mono'
    (continuous_mul_exp_neg hφ hg.continuous).aestronglyMeasurable
    (.of_forall fun z ↦ ?_))).eLpNorm_lt_top
  rw [norm_mul_ofReal_exp]
  exact h z

/-- The sampling inequality for `(1 - ε) φ`: apply the one of the Fekete set for `A¹_φ` to the
product of the function and the kernel of the weight `ε φ`. -/
private lemma norm_mul_exp_le_tsum_of_fekete (hφ : IsWeight m M φ) {Λ : Set (Cn n)}
    (hsam : ∀ g, MemFock φ 1 g → ∀ z, ENNReal.ofReal (‖g z‖ * Real.exp (-φ z)) ≤
      ∑' a : Λ, ENNReal.ofReal (‖g a‖ * Real.exp (-φ a)))
    {ε c C : ℝ} (hc : 0 < c) (hC : 0 < C) {k : Cn n → Cn n → ℂ}
    (hkd : ∀ w, Differentiable ℂ fun z ↦ k z w)
    (hklow : ∀ z, c * Real.exp (ε * φ z) ≤ ‖k z z‖ * Real.exp (-(ε * φ z)))
    (hkoff : ∀ z w, ‖k z w‖ * Real.exp (-(ε * φ z)) ≤
      C * Real.exp (-c * ‖z - w‖) * Real.exp (ε * φ w))
    (f : Cn n → ℂ) (hf : MemFock (fun z ↦ (1 - ε) * φ z) ∞ f) (z : Cn n) :
    ENNReal.ofReal (‖f z‖ * Real.exp (-((1 - ε) * φ z))) ≤
      ∑' a : Λ, ENNReal.ofReal (C / c * Real.exp (-c * ‖(a : Cn n) - z‖)) *
        ENNReal.ofReal (‖f a‖ * Real.exp (-((1 - ε) * φ a))) := by
  set W : Cn n → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (C / c * Real.exp (-c * ‖x‖)) with hWdef
  change _ ≤ ∑' a : Λ, W (a - z) * ENNReal.ofReal (‖f a‖ * Real.exp (-((1 - ε) * φ a)))
  set v : Cn n → ℝ := fun w ↦ ‖f w‖ * Real.exp (-((1 - ε) * φ w)) with hv
  have hv0 (w : Cn n) : 0 ≤ v w := by positivity
  have hvS (w : Cn n) : v w ≤ (fockNorm (fun z ↦ (1 - ε) * φ z) ∞ f).toReal := by
    refine (ENNReal.ofReal_le_iff_le_toReal hf.2.ne).1 ?_
    rw [fockNorm, ite_eq_left rfl]
    exact le_iSup (fun w ↦ ENNReal.ofReal (‖f w‖ * Real.exp (-((1 - ε) * φ w)))) w
  have hgv (w : Cn n) :
      ‖f w * k w z‖ * Real.exp (-φ w) = v w * (‖k w z‖ * Real.exp (-(ε * φ w))) := by
    have : Real.exp (-φ w) =
        Real.exp (-((1 - ε) * φ w)) * Real.exp (-(ε * φ w)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [norm_mul, this, hv]
    ring
  have hgle (w : Cn n) : ‖f w * k w z‖ * Real.exp (-φ w) ≤
      v w * (C * Real.exp (-c * ‖w - z‖) * Real.exp (ε * φ z)) := by
    rw [hgv]
    exact mul_le_mul_of_nonneg_left (hkoff w z) (hv0 w)
  have hg : MemFock φ 1 fun w ↦ f w * k w z := by
    refine memFock_one_of_le_exp hφ.continuous (hf.1.mul (hkd _)) hc z
      (A := (fockNorm (fun z ↦ (1 - ε) * φ z) ∞ f).toReal * C * Real.exp (ε * φ z))
      fun w ↦ (hgle w).trans ?_
    refine (mul_le_mul_of_nonneg_right (hvS w) (by positivity)).trans_eq ?_
    ring
  set E := Real.exp (ε * φ z)
  have hcE : ENNReal.ofReal (c * E) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  refine (ENNReal.mul_le_mul_iff_left hcE ENNReal.ofReal_ne_top).1 ?_
  calc ENNReal.ofReal (v z) * ENNReal.ofReal (c * E)
      ≤ ENNReal.ofReal (‖f z * k z z‖ * Real.exp (-φ z)) := by
        rw [← ENNReal.ofReal_mul (hv0 z), hgv]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hv0 z))
        exact hklow z
    _ ≤ ∑' a : Λ, ENNReal.ofReal (‖f a * k a z‖ * Real.exp (-φ a)) := hsam _ hg z
    _ ≤ ∑' a : Λ, W (a - z) * ENNReal.ofReal (v a) * ENNReal.ofReal (c * E) := by
        refine tsum_le_tsum fun a ↦ ?_
        rw [hWdef, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (hv0 _))]
        refine ENNReal.ofReal_le_ofReal ((hgle a).trans_eq ?_)
        field_simp
    _ = (∑' a : Λ, W (a - z) * ENNReal.ofReal (v a)) * ENNReal.ofReal (c * E) :=
        ENNReal.tsum_mul_right

/-- **Theorem 1.1**, first part, for all exponents. -/
theorem exists_interpolating_and_sampling (hφ : IsWeight m M φ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) :
    ∃ Λ : Set (Cn n), IsSeparated Λ ∧ ∀ p : ℝ≥0∞, 1 ≤ p →
      IsInterpolatingSeq (fun z ↦ (1 + ε) * φ z) p Λ ∧
        IsSamplingSeq (fun z ↦ (1 - ε) * φ z) p Λ := by
  obtain ⟨Λ, h, hsep, hhd, hhb, hlag, hsam⟩ := exists_fekete_fock hφ
  have hrel : IsRelativelySeparated Λ := hsep.isRelativelySeparated
  have hεφ := IsWeight_const_mul hφ hε
  obtain ⟨c, C, hc, hC, hker⟩ := exists_kernel_bounds n (mul_pos hε hφ.pos) (ε * M)
  obtain ⟨hdiag, hoff⟩ := hker _ hεφ
  set k := fockKernel fun x ↦ ε * φ x with hk
  have hkreal (z : Cn n) : k z z = ((k z z).re : ℂ) := by
    rw [hk, fockKernel_self hεφ, ofReal_re]
  have hkpos (z : Cn n) : 0 < (k z z).re :=
    pos_of_mul_pos_left (hc.trans_le (hdiag z)) (Real.exp_pos _).le
  have hklow (z : Cn n) : c * Real.exp (ε * φ z) ≤ (k z z).re * Real.exp (-(ε * φ z)) := by
    refine (mul_le_mul_of_nonneg_right (hdiag z) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have hkoff (z w : Cn n) : ‖k z w‖ * Real.exp (-(ε * φ z)) ≤
      C * Real.exp (-c * ‖z - w‖) * Real.exp (ε * φ w) := by
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (hoff z w) (Real.exp_pos _).le)
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  set W : Cn n → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (C / c * Real.exp (-c * ‖x‖))
  have hW : amalgamNorm W < ∞ := amalgamNorm_exp_lt_top _ hc
  refine ⟨Λ, hsep, fun p hp ↦ ⟨?_, ?_⟩⟩
  · have hψ := IsWeight_const_mul hφ (t := 1 + ε) (by linarith)
    refine isInterpolatingSeq_of_lagrange hψ hrel hW
      (l := fun a z ↦ h a z * k z a * ((Real.exp (ε * φ a) / (k a a).re : ℝ) : ℂ))
      (fun a ↦ ((hhd a).mul (differentiable_fockKernel hεφ _)).mul_const _) (fun a z ↦ ?_)
      (fun a b ↦ ?_) hp
    · refine ENNReal.ofReal_le_ofReal ?_
      have hq : Real.exp (ε * φ a) / (k a a).re * Real.exp (ε * φ a) ≤ 1 / c := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (hkpos _) hc, one_mul]
        have := mul_le_mul_of_nonneg_right (hklow a) (Real.exp_pos (ε * φ a)).le
        rw [mul_assoc (k a a).re, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          mul_one] at this
        linarith
      have he : Real.exp (-((1 + ε) * φ z)) = Real.exp (-φ z) * Real.exp (-(ε * φ z)) := by
        rw [← Real.exp_add]
        ring_nf
      calc ‖h a z * k z a * ((Real.exp (ε * φ a) / (k a a).re : ℝ) : ℂ)‖ *
            Real.exp (-((1 + ε) * φ z))
          = (‖h a z‖ * Real.exp (-φ z)) * (‖k z a‖ * Real.exp (-(ε * φ z))) *
              (Real.exp (ε * φ a) / (k a a).re) := by
            rw [norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (hkpos _).le), he]
            ring
        _ ≤ 1 * (C * Real.exp (-c * ‖z - a‖) * Real.exp (ε * φ a)) *
              (Real.exp (ε * φ a) / (k a a).re) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (hhb a z) (hkoff z a) (by positivity) zero_le_one)
              (div_nonneg (Real.exp_pos _).le (hkpos _).le)
        _ = C * Real.exp (-c * ‖z - a‖) *
              (Real.exp (ε * φ a) / (k a a).re * Real.exp (ε * φ a)) := by ring
        _ ≤ C * Real.exp (-c * ‖z - a‖) * (1 / c) := by gcongr
        _ = C / c * Real.exp (-c * ‖z - a‖) := by ring
    · simp only [hlag a b]
      split_ifs with hab
      · subst hab
        rw [hkreal, ofReal_re, ← ofReal_mul, ← ofReal_mul, mul_assoc,
          mul_div_cancel₀ _ (hkpos _).ne', ← Real.exp_add]
        ring_nf
      · rw [zero_mul, zero_mul]
  · have hψ := IsWeight_const_mul hφ (t := 1 - ε) (by linarith)
    exact isSamplingSeq_of_envelope hψ hrel hW (norm_mul_exp_le_tsum_of_fekete hφ hsam hc hC
      (fun w ↦ differentiable_fockKernel hεφ w)
      (fun z ↦ (hklow z).trans
        (mul_le_mul_of_nonneg_right (re_le_norm _) (Real.exp_pos _).le)) hkoff) hp

/-- The lower density is at most the upper density. -/
private lemma lowerDensity_le_upperDensity (φ : Cn n → ℝ) (Λ : Set (Cn n)) :
    lowerDensity φ Λ ≤ upperDensity φ Λ :=
  (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
    (limsup_le_limsup (.of_forall fun _ ↦ iInf_le_iSup) (by isBoundedDefault)
      (by isBoundedDefault))

/-- By Proposition 4.2 the Bergman masses of `φ` and `(1 + δ) φ` are comparable with constants
close to `1`. -/
private lemma eventually_bergmanMass (hφ : IsWeight m M φ) {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ (z : Cn n) (r : ℝ),
      ENNReal.ofReal (1 - η) * bergmanMass φ z r ≤ bergmanMass (fun x ↦ (1 + δ) * φ x) z r ∧
        bergmanMass (fun x ↦ (1 + δ) * φ x) z r ≤
          ENNReal.ofReal (1 + η) * bergmanMass φ z r := by
  obtain ⟨c, C, hc, -, hker⟩ := exists_kernel_bounds n hφ.pos M
  have hpos (w : Cn n) : 0 < (fockKernel φ w w).re * Real.exp (-2 * φ w) :=
    hc.trans_le ((hker φ hφ).1 w)
  filter_upwards [Metric.tendstoUniformly_iff.1 (tendstoUniformly_diagonal hφ).2 η hη]
    with δ hδ z r
  have h (w : Cn n) :
      (1 - η) * ((fockKernel φ w w).re * Real.exp (-2 * φ w)) ≤
          (fockKernel (fun x ↦ (1 + δ) * φ x) w w).re * Real.exp (-2 * ((1 + δ) * φ w)) ∧
        (fockKernel (fun x ↦ (1 + δ) * φ x) w w).re * Real.exp (-2 * ((1 + δ) * φ w)) ≤
          (1 + η) * ((fockKernel φ w w).re * Real.exp (-2 * φ w)) := by
    have := hδ w
    rw [Real.dist_eq, abs_sub_lt_iff] at this
    constructor
    · exact (le_div_iff₀ (hpos w)).1 (by linarith [this.1])
    · exact (div_le_iff₀ (hpos w)).1 (by linarith [this.2])
  unfold bergmanMass
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w ↦ ?_
    rw [← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (h w).1
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w ↦ ?_
    rw [← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (h w).2

private lemma div_le_mul_div {a u v k : ℝ≥0∞} (hk : k ≠ 0) (hk' : k ≠ ∞) (h : v ≤ k * u) :
    a / u ≤ k * (a / v) := by
  refine (ENNReal.div_le_div_left (ENNReal.div_le_of_le_mul' h) a).trans_eq ?_
  rw [div_eq_mul_inv, ENNReal.inv_div (.inl hk') (.inl hk), div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- **Theorem 1.1**, second part. -/
theorem iInf_upperDensity_eq_one [NeZero n] (hφ : IsWeight m M φ) :
    ⨅ (Λ : Set (Cn n)) (_ : IsSamplingSeq φ 2 Λ), upperDensity φ Λ = 1 := by
  refine le_antisymm ?_ (le_iInf₂ fun Λ hΛ ↦
    (one_le_lowerDensity hφ hΛ).trans (lowerDensity_le_upperDensity φ Λ))
  have htend : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (1 + η)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (1 + η)) (𝓝 0) (𝓝 (ENNReal.ofReal (1 + 0))) :=
      ENNReal.tendsto_ofReal (tendsto_const_nhds.add tendsto_id)
    rw [add_zero, ENNReal.ofReal_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with η hη
  have hlim : Tendsto (fun ε : ℝ ↦ (1 + ε) / (1 - ε) - 1) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun ε : ℝ ↦ (1 + ε) / (1 - ε) - 1) 0 :=
      ((continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (by norm_num)).sub continuousAt_const
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hmass, hε⟩ := ((hlim.eventually (eventually_bergmanMass hφ hη.1 hη.2)).and
    (Ioo_mem_nhdsGT one_pos)).exists
  have h1ε : 0 < 1 - ε := by linarith [hε.2]
  obtain ⟨Λ, -, hΛ⟩ := exists_interpolating_and_sampling
    (IsWeight_const_mul hφ (inv_pos.2 h1ε)) hε.1 hε.2
  have hs : (fun z ↦ (1 - ε) * ((1 - ε)⁻¹ * φ z)) = φ :=
    funext fun z ↦ mul_inv_cancel_left₀ h1ε.ne' _
  have hi : (fun z ↦ (1 + ε) * ((1 - ε)⁻¹ * φ z)) =
      fun z ↦ (1 + ((1 + ε) / (1 - ε) - 1)) * φ z := by
    funext z
    ring
  have hsam := (hΛ 2 one_le_two).2
  have hint := (hΛ 2 one_le_two).1
  rw [hs] at hsam
  rw [hi] at hint
  have hψ := IsWeight_const_mul hφ (t := 1 + ((1 + ε) / (1 - ε) - 1))
    (by rw [add_sub_cancel]; exact div_pos (by linarith [hε.1]) h1ε)
  have hup := upperDensity_le_one hψ hint
  have hk0 : ENNReal.ofReal (1 + η) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    linarith [hη.1]
  refine iInf₂_le_of_le Λ hsam ?_
  calc upperDensity φ Λ
      ≤ limsup (fun r : ℝ ↦ ENNReal.ofReal (1 + η) * ⨆ z, ((Λ ∩ ball z r).encard : ℝ≥0∞) /
          bergmanMass (fun x ↦ (1 + ((1 + ε) / (1 - ε) - 1)) * φ x) z r) atTop := by
        refine limsup_le_limsup (.of_forall fun r ↦ iSup_le fun z ↦ ?_) (by isBoundedDefault)
          (by isBoundedDefault)
        exact (div_le_mul_div hk0 ENNReal.ofReal_ne_top (hmass z r).2).trans
          (by gcongr; exact le_iSup (fun z ↦ ((Λ ∩ ball z r).encard : ℝ≥0∞) /
            bergmanMass (fun x ↦ (1 + ((1 + ε) / (1 - ε) - 1)) * φ x) z r) z)
    _ = ENNReal.ofReal (1 + η) *
          upperDensity (fun x ↦ (1 + ((1 + ε) / (1 - ε) - 1)) * φ x) Λ :=
        ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (1 + η) := mul_le_of_le_one_right' hup

/-- **Theorem 1.1**, second part. -/
theorem iSup_lowerDensity_eq_one [NeZero n] (hφ : IsWeight m M φ) :
    ⨆ (Λ : Set (Cn n)) (_ : IsInterpolatingSeq φ 2 Λ), lowerDensity φ Λ = 1 := by
  refine le_antisymm (iSup₂_le fun Λ hΛ ↦
    (lowerDensity_le_upperDensity φ Λ).trans (upperDensity_le_one hφ hΛ)) ?_
  have htend : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (1 - η)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (1 - η)) (𝓝 0) (𝓝 (ENNReal.ofReal (1 - 0))) :=
      ENNReal.tendsto_ofReal (tendsto_const_nhds.sub tendsto_id)
    rw [sub_zero, ENNReal.ofReal_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with η hη
  have hlim : Tendsto (fun ε : ℝ ↦ (1 - ε) / (1 + ε) - 1) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun ε : ℝ ↦ (1 - ε) / (1 + ε) - 1) 0 :=
      ((continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id)
        (by norm_num)).sub continuousAt_const
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hmass, hε⟩ := ((hlim.eventually (eventually_bergmanMass hφ hη.1 hη.2)).and
    (Ioo_mem_nhdsGT one_pos)).exists
  have h1ε : 0 < 1 + ε := by linarith [hε.1]
  obtain ⟨Λ, -, hΛ⟩ := exists_interpolating_and_sampling
    (IsWeight_const_mul hφ (inv_pos.2 h1ε)) hε.1 hε.2
  have hi : (fun z ↦ (1 + ε) * ((1 + ε)⁻¹ * φ z)) = φ :=
    funext fun z ↦ mul_inv_cancel_left₀ h1ε.ne' _
  have hs : (fun z ↦ (1 - ε) * ((1 + ε)⁻¹ * φ z)) =
      fun z ↦ (1 + ((1 - ε) / (1 + ε) - 1)) * φ z := by
    funext z
    ring
  have hsam := (hΛ 2 one_le_two).2
  have hint := (hΛ 2 one_le_two).1
  rw [hs] at hsam
  rw [hi] at hint
  have hψ := IsWeight_const_mul hφ (t := 1 + ((1 - ε) / (1 + ε) - 1))
    (by rw [add_sub_cancel]; exact div_pos (by linarith [hε.2]) h1ε)
  have hlow := one_le_lowerDensity hψ hsam
  have hk0 : ENNReal.ofReal (1 - η) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    linarith [hη.2]
  refine le_iSup₂_of_le Λ hint ?_
  calc ENNReal.ofReal (1 - η)
      ≤ ENNReal.ofReal (1 - η) *
          lowerDensity (fun x ↦ (1 + ((1 - ε) / (1 + ε) - 1)) * φ x) Λ :=
        le_mul_of_one_le_right' hlow
    _ = liminf (fun r : ℝ ↦ ENNReal.ofReal (1 - η) * ⨅ z, ((Λ ∩ ball z r).encard : ℝ≥0∞) /
          bergmanMass (fun x ↦ (1 + ((1 - ε) / (1 + ε) - 1)) * φ x) z r) atTop :=
        (ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top).symm
    _ ≤ lowerDensity φ Λ := by
        refine liminf_le_liminf (.of_forall fun r ↦ le_iInf fun z ↦ ?_) (by isBoundedDefault)
          (by isBoundedDefault)
        refine (mul_le_mul_right (iInf_le _ z) _).trans ?_
        have hu : bergmanMass φ z r ≤ (ENNReal.ofReal (1 - η))⁻¹ *
            bergmanMass (fun x ↦ (1 + ((1 - ε) / (1 + ε) - 1)) * φ x) z r := by
          refine le_of_eq_of_le ?_ (mul_le_mul_right (hmass z r).1 _)
          rw [← mul_assoc, ENNReal.inv_mul_cancel hk0 ENNReal.ofReal_ne_top, one_mul]
        refine (mul_le_mul_right (div_le_mul_div (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
          (ENNReal.inv_ne_top.2 hk0) hu) _).trans_eq ?_
        rw [← mul_assoc, ENNReal.mul_inv_cancel hk0 ENNReal.ofReal_ne_top, one_mul]

end SD
