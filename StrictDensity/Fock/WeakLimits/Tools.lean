/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.Compactness
public import StrictDensity.Fock.Frame

/-!
# Auxiliary facts for weak limits of sampling and interpolating sets

Bounds for the normalized kernel, tails of sums over relatively separated families, the convergence
of such sums over weakly convergent sets, and the truncated reproducing formula.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ} {m M : ℝ}

/-- A translate of a weight, without change of gauge. -/
theorem isWeight_comp_add {φ : Cn n → ℝ} (hφ : IsWeight m M φ) (a : Cn n) :
    IsWeight m M fun z ↦ φ (z + a) := by
  have h := IsWeight_translate hφ (-a) (H := fun _ ↦ 0) (differentiable_const 0)
  simpa only [sub_neg_eq_add, Complex.zero_re, add_zero] using h

/-- The absolute value of the normalized kernel. -/
theorem norm_normKernel (φ : Cn n → ℝ) (z w : Cn n) :
    ‖normKernel φ z w‖ = ‖fockKernel φ z w‖ * Real.exp (-φ z - φ w) := by
  rw [normKernel, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]

/-- The normalized kernel of the weight `φ(· + a) + Re H` is that of `φ` translated, up to factors
of modulus one. -/
theorem normKernel_comp_add {φ : Cn n → ℝ} (hφ : IsWeight m M φ) (a : Cn n) {H : Cn n → ℂ}
    (hH : Differentiable ℂ H) (z w : Cn n) :
    normKernel φ (z + a) (w + a) = conj (cexp (I * (H z).im)) * cexp (I * (H w).im) *
      normKernel (fun x ↦ φ (x + a) + (H x).re) z w := by
  set u : Cn n → ℂ := fun v ↦ cexp (I * (H v).im) with hu
  set ψ : Cn n → ℝ := fun x ↦ φ (x + a) + (H x).re with hψ
  change normKernel φ (z + a) (w + a) = conj (u z) * u w * normKernel ψ z w
  have h1 : normKernel ψ z w = u z * conj (u w) * normKernel φ (z + a) (w + a) := by
    have h2 := fockKernel_translate hφ (-a) hH z w
    simp only [sub_neg_eq_add] at h2
    have h3 : ∀ v, cexp (H v) = (Real.exp (H v).re : ℂ) * u v := fun v ↦ by
      rw [hu, ofReal_exp, ← Complex.exp_add, mul_comm I, re_add_im]
    have h4 : (Real.exp (-ψ z - ψ w) : ℂ) * (Real.exp (H z).re : ℂ) * (Real.exp (H w).re : ℂ) =
        (Real.exp (-φ (z + a) - φ (w + a)) : ℂ) := by
      rw [← ofReal_mul, ← ofReal_mul, ← Real.exp_add, ← Real.exp_add]
      congr 2
      simp only [hψ]
      ring
    rw [← hψ] at h2
    rw [normKernel, normKernel, h2, h3, h3, map_mul, conj_ofReal, ← h4]
    ring
  have h5 : ∀ v, conj (u v) * u v = 1 := fun v ↦ by
    rw [mul_comm, mul_conj', show ‖u v‖ = 1 from norm_exp_I_mul_ofReal _, ofReal_one, one_pow]
  rw [h1]
  linear_combination (-(normKernel φ (z + a) (w + a)) * conj (u w) * u w) * h5 z
    - normKernel φ (z + a) (w + a) * h5 w

/-- Sums of exponentials over relatively separated families are uniformly bounded. -/
theorem exists_tsum_exp_le (n N : ℕ) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ≥0, ∀ {J : Type} (y : J → Cn n), IsRelSep N y → ∀ z,
      ∑' j, ENNReal.ofReal (C * Real.exp (-c * ‖z - y j‖)) ≤ B := by
  obtain ⟨C₀, hC₀⟩ := exists_tsum_le (Cn n)
  set Θ : Cn n → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (C * Real.exp (-c * ‖x‖)) with hΘ
  have htop : (C₀ : ℝ≥0∞) * N * amalgamNorm Θ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top N))
      (amalgamNorm_exp_lt_top C hc).ne
  refine ⟨((C₀ : ℝ≥0∞) * N * amalgamNorm Θ).toNNReal, fun y hy z ↦ ?_⟩
  rw [ENNReal.coe_toNNReal htop]
  refine le_of_eq_of_le (tsum_congr fun j ↦ ?_) (hC₀ Θ N y hy z)
  rw [hΘ, norm_sub_rev]

/-- The sum of an envelope over the far points of a relatively separated family is small,
uniformly in the family. -/
theorem exists_tsum_tail_le {W : Cn n → ℝ≥0∞} (hW : amalgamNorm W < ∞) (N : ℕ) (z : Cn n)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ r₀ : ℝ, ∀ r, r₀ ≤ r → ∀ {J : Type} (y : J → Cn n), IsRelSep N y →
      ∑' j, {u : Cn n | r ≤ ‖u‖}.indicator (fun u ↦ W (u - z)) (y j) ≤ ε := by
  obtain ⟨C, hC⟩ := exists_tsum_indicator_le (Cn n)
  set T : ℕ → Set (Cn n) := fun k ↦ {u | (k : ℝ) ≤ ‖u‖} with hT
  have h0 : Tendsto (fun k : ℕ ↦ ∫⁻ u, (T k).indicator (sup1 W) u) atTop (𝓝 0) := by
    have h := (tendsto_setLIntegral_sup1_tail hW).comp
      (tendsto_atTop_add_const_right atTop (-1) (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun k ↦ ?_
    refine (lintegral_indicator_le _ _).trans (lintegral_mono_set fun u hu ↦ ?_)
    change (k : ℝ) ≤ ‖u‖ at hu
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    linarith
  have h1 : Tendsto (fun k : ℕ ↦ (C : ℝ≥0∞) * N * ∫⁻ u, (T k).indicator (sup1 W) u) atTop
      (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞) * N) h0
      (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top N)))
    rwa [mul_zero] at this
  obtain ⟨k, hk⟩ := (h1.eventually (ge_mem_nhds (pos_iff_ne_zero.2 hε))).exists
  refine ⟨k + ‖z‖ + 1, fun r hr J y hy ↦ ?_⟩
  set S : Set (Cn n) := {u | r ≤ ‖u + z‖} with hS
  have hsum : ∀ j, {u : Cn n | r ≤ ‖u‖}.indicator (fun u ↦ W (u - z)) (y j) =
      S.indicator W (y j - z) := fun j ↦ by
    classical
    simp only [hS, Set.indicator_apply, mem_ofPred_eq, sub_add_cancel]
  rw [tsum_congr hsum]
  refine (hC W N y hy S z).trans (le_trans ?_ hk)
  refine mul_le_mul' le_rfl ?_
  rw [← lintegral_indicator isOpen_thickening.measurableSet]
  refine lintegral_mono fun u ↦ ?_
  by_cases hu : u ∈ thickening 1 S
  swap
  · simp [hu]
  have huT : u ∈ T k := by
    obtain ⟨w, hw, hvw⟩ := mem_thickening_iff.1 hu
    rw [hS, mem_ofPred_eq] at hw
    rw [dist_eq_norm] at hvw
    have h2 := norm_add_le w z
    have h3 := norm_le_norm_add_norm_sub u w
    rw [hT, mem_ofPred_eq]
    linarith
  rw [indicator_of_mem hu, indicator_of_mem huT]

/-- Locally uniform convergence along a subsequence. -/
theorem tendstoLocallyUniformly_subseq {α β : Type*} [TopologicalSpace α] [UniformSpace β]
    {F : ℕ → α → β} {f : α → β} (h : TendstoLocallyUniformly F f atTop) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) : TendstoLocallyUniformly (fun j ↦ F (k j)) f atTop := by
  intro u hu x
  obtain ⟨t, ht, h⟩ := h u hu x
  exact ⟨t, ht, hk.eventually h⟩

/-- A bounded entire function belongs to `A^∞_φ`. -/
theorem memFock_top_of_le {φ : Cn n → ℝ} {f : Cn n → ℂ} (hf : Differentiable ℂ f) {S : ℝ}
    (h : ∀ z, ‖f z‖ * Real.exp (-φ z) ≤ S) :
    MemFock φ ∞ f ∧ fockNorm φ ∞ f ≤ ENNReal.ofReal S := by
  have h1 : fockNorm φ ∞ f ≤ ENNReal.ofReal S := by
    rw [fockNorm, ite_eq_left rfl]
    exact iSup_le fun z ↦ ENNReal.ofReal_le_ofReal (h z)
  exact ⟨⟨hf, h1.trans_lt ENNReal.ofReal_lt_top⟩, h1⟩

/-- The functions of `A^∞_φ` are bounded. -/
theorem exists_le_of_memFock_top {φ : Cn n → ℝ} {f : Cn n → ℂ} (hf : MemFock φ ∞ f) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ z, ‖f z‖ * Real.exp (-φ z) ≤ S := by
  refine ⟨(fockNorm φ ∞ f).toReal, ENNReal.toReal_nonneg, fun z ↦ ?_⟩
  refine (ENNReal.ofReal_le_iff_le_toReal hf.2.ne).1 ?_
  rw [fockNorm, ite_eq_left rfl]
  exact le_iSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) z

/-- A uniform separation bound gives a uniform bound of the relative separation. -/
theorem exists_isRelSep_of_le_dist (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {J : Type} (y : J → Cn n), Function.Injective y →
      (∀ a b, a ≠ b → δ ≤ dist (y a) (y b)) → IsRelSep N y := by
  obtain ⟨N, hN⟩ := exists_encard_le_of_le_dist (E := Cn n) hδ
  refine ⟨N, fun y hy hsep z ↦ ?_⟩
  rw [← hy.encard_image, image_preimage_eq_range_inter]
  refine hN _ ?_ z
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
  exact hsep a b fun h ↦ hab (h ▸ rfl)

/-- If the terms of a series are bounded by an envelope at the points `p x`, and `s` contains all
the indices with `p x` near the origin, the remainder is bounded by the tail of the envelope. -/
private theorem norm_tsum_sub_sum_le {J : Type} {p : J → Cn n} {W : Cn n → ℝ≥0∞} {z : Cn n}
    {r ε : ℝ} (hε : 0 ≤ ε)
    (htail : ∑' x, {u : Cn n | r ≤ ‖u‖}.indicator (fun u ↦ W (u - z)) (p x) ≤ ENNReal.ofReal ε)
    {v : J → ℂ} (hv : Summable v) {s : Finset J} (hfar : ∀ x ∉ s, r ≤ ‖p x‖)
    (hvW : ∀ x, ‖v x‖ₑ ≤ W (p x - z)) : ‖∑' x, v x - ∑ x ∈ s, v x‖ ≤ ε := by
  rw [← hv.sum_add_tsum_compl (s := s), add_sub_cancel_left,
    ← ENNReal.ofReal_le_ofReal_iff hε, ofReal_norm]
  refine eNorm_tsum_le_tsum_eNorm.trans (le_trans ?_ htail)
  refine le_trans (tsum_le_tsum fun x ↦ ?_)
    (tsum_comp_le_tsum_of_injective
      (f := fun x : ((s : Set J)ᶜ : Set J) ↦ (x : J)) Subtype.val_injective _)
  rw [indicator_of_mem (show p (x : J) ∈ {u : Cn n | r ≤ ‖u‖} from hfar _ x.property)]
  exact hvW _

/-- The terms at the points near the origin of a set that is close to the separated set `Γ` can be
indexed by the points of `Γ`. -/
private theorem exists_finset_sum_eq {J : Type} (p : J → Cn n) (hp : Function.Injective p)
    {δ : ℝ} (hsep : ∀ a b, a ≠ b → δ ≤ dist (p a) (p b)) {Γ : Set (Cn n)}
    (hΓsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b) (T : Finset Γ) {r η : ℝ}
    (hTmem : ∀ γ : Γ, γ ∈ T ↔ ‖(γ : Cn n)‖ ≤ r + 1) (y : Γ → Cn n) (v : J → ℂ) (g : Γ → ℂ)
    (hη1 : η ≤ 1) (hη3 : η ≤ δ / 3) (hη0 : ∀ γ ∈ T, (y γ ∈ range p ∧ dist (y γ) γ < η) ∧
      ∀ x, p x = y γ → v x = g γ) (hcov : range p ∩ ball 0 r ⊆ thickening η Γ) :
    ∃ s : Finset J, ∑ x ∈ s, v x = ∑ γ ∈ T, g γ ∧ ∀ x ∉ s, r ≤ ‖p x‖ := by
  classical
  have hex : ∀ γ ∈ T, ∃ x, p x = y γ := fun γ hγ ↦ (hη0 γ hγ).1.1
  set s : Finset J := (T.image y).preimage p hp.injOn with hs
  have hsmem : ∀ x, x ∈ s ↔ ∃ γ ∈ T, y γ = p x := fun x ↦ by
    rw [hs, Finset.mem_preimage, Finset.mem_image]
  refine ⟨s, ?_, fun x hx ↦ ?_⟩
  · symm
    refine Finset.sum_bij (fun γ hγ ↦ (hex γ hγ).choose) (fun γ hγ ↦ ?_) (fun a ha b hb hab ↦ ?_)
      (fun x hx ↦ ?_) (fun γ hγ ↦ ?_)
    · exact (hsmem _).2 ⟨γ, hγ, (hex γ hγ).choose_spec.symm⟩
    · have h1 : y a = y b := by
        rw [← (hex a ha).choose_spec, ← (hex b hb).choose_spec, hab]
      by_contra hne
      have h2 := hΓsep a a.property b b.property fun h ↦ hne (Subtype.ext h)
      have h3 := (hη0 a ha).1.2
      have h4 := (hη0 b hb).1.2
      rw [h1] at h3
      have h5 := dist_nonneg (x := y b) (y := (b : Cn n))
      linarith [dist_triangle_left (a : Cn n) b (y b)]
    · obtain ⟨γ, hγ, hγx⟩ := (hsmem x).1 hx
      exact ⟨γ, hγ, hp (by rw [(hex γ hγ).choose_spec, hγx])⟩
    · exact ((hη0 γ hγ).2 _ (hex γ hγ).choose_spec).symm
  · by_contra! hlt
    obtain ⟨b, hb, hxb⟩ := mem_thickening_iff.1
      (hcov ⟨mem_range_self x, mem_ball_zero_iff.2 hlt⟩)
    have hbT : (⟨b, hb⟩ : Γ) ∈ T := by
      rw [hTmem]
      have h1 := norm_le_norm_add_norm_sub (p x) b
      rw [← dist_eq_norm] at h1
      change ‖b‖ ≤ r + 1
      linarith
    obtain ⟨x', hx'⟩ := hex _ hbT
    have hxx : x = x' := by
      by_contra hne
      have h1 := hsep x x' hne
      have h2 := (hη0 _ hbT).1.2
      rw [← hx'] at h2
      change dist (p x') b < η at h2
      have h3 := dist_nonneg (x := p x) (y := b)
      linarith [dist_triangle_right (p x) (p x') b]
    exact hx ((hsmem x).2 ⟨_, hbT, by rw [hxx, hx']⟩)

/-- Convergence of sums over sets that converge weakly to a separated set `Γ`: the terms decay
uniformly, and the terms at the points that tend to `γ ∈ Γ` converge. -/
theorem tendsto_tsum_of_weakConv {J : ℕ → Type} (p : ∀ j, J j → Cn n)
    (hp : ∀ j, Function.Injective (p j)) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ j a b, a ≠ b → δ ≤ dist (p j a) (p j b)) {Γ : Set (Cn n)}
    (hΓ : WeakConv (fun j ↦ range (p j)) Γ) (hΓsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b)
    (y : Γ → ℕ → Cn n) (hy : ∀ γ, ∀ᶠ j in atTop, y γ j ∈ range (p j))
    (hyt : ∀ γ : Γ, Tendsto (y γ) atTop (𝓝 γ)) {v : ∀ j, J j → ℂ} {g : Γ → ℕ → ℂ}
    {V : Γ → ℂ} {C c : ℝ} (hc : 0 < c) (z : Cn n)
    (hv : ∀ᶠ j in atTop, ∀ x, ‖v j x‖ ≤ C * Real.exp (-c * ‖z - p j x‖))
    (hg : ∀ γ, ∀ᶠ j in atTop, ∀ x, p j x = y γ j → v j x = g γ j)
    (hgV : ∀ γ, Tendsto (g γ) atTop (𝓝 (V γ))) :
    Tendsto (fun j ↦ ∑' x, v j x) atTop (𝓝 (∑' γ, V γ)) := by
  classical
  obtain ⟨N, hN⟩ := exists_isRelSep_of_le_dist n hδ
  have hrel : ∀ j, IsRelSep N (p j) := fun j ↦ hN _ (hp j) (hsep j)
  have hΓrel : IsRelSep N ((↑) : Γ → Cn n) := hN _ Subtype.val_injective fun a b hab ↦
    hΓsep a a.property b b.property fun h ↦ hab (Subtype.ext h)
  set W : Cn n → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (C * Real.exp (-c * ‖x‖)) with hWdef
  have hW : amalgamNorm W < ∞ := amalgamNorm_exp_lt_top C hc
  have hWz : ∀ u, W (u - z) = ENNReal.ofReal (C * Real.exp (-c * ‖z - u‖)) := fun u ↦ by
    rw [hWdef, norm_sub_rev]
  obtain ⟨B, hB⟩ := exists_tsum_exp_le n N C hc
  have hVbound : ∀ γ : Γ, ‖V γ‖ₑ ≤ W (γ - z) := by
    intro γ
    have hb : Tendsto (fun j ↦ C * Real.exp (-c * ‖z - y γ j‖)) atTop
        (𝓝 (C * Real.exp (-c * ‖z - γ‖))) :=
      Tendsto.const_mul C (Real.continuous_exp.continuousAt.tendsto.comp
        (Tendsto.const_mul (-c) ((hyt γ).const_sub z).norm))
    have hle : ‖V γ‖ ≤ C * Real.exp (-c * ‖z - γ‖) := by
      refine le_of_tendsto_of_tendsto (hgV γ).norm hb ?_
      filter_upwards [hv, hg γ, hy γ] with j h1 h2 ⟨x, hx⟩
      rw [← h2 x hx, ← hx]
      exact h1 x
    rw [hWz, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hle
  have hVsum : Summable V := by
    refine Summable.of_eNorm (ne_top_of_le_ne_top (b := (B : ℝ≥0∞)) ENNReal.coe_ne_top ?_)
    refine (tsum_le_tsum fun γ ↦ (hVbound γ).trans_eq (hWz _)).trans ?_
    exact hB _ hΓrel z
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hε4 : ENNReal.ofReal (ε / 4) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  obtain ⟨r₀, hr₀⟩ := exists_tsum_tail_le hW N z hε4
  obtain ⟨r, hr0, hr1⟩ : ∃ r : ℝ, r₀ ≤ r ∧ 1 ≤ r :=
    ⟨max r₀ 1, le_max_left _ _, le_max_right _ _⟩
  have hfin : {γ : Γ | (γ : Cn n) ∈ closedBall 0 (r + 1)}.Finite := by
    obtain ⟨N', hN'⟩ := IsRelSep.exists_encard_le (E := Cn n) N (r + 2)
    have h1 : (((↑) : Γ → Cn n) ⁻¹' ball (0 : Cn n) (r + 2)).Finite :=
      finite_of_encard_le_coe (hN' hΓrel 0)
    refine h1.subset fun γ (hγ : (γ : Cn n) ∈ closedBall (0 : Cn n) (r + 1)) ↦ ?_
    change (γ : Cn n) ∈ ball (0 : Cn n) (r + 2)
    rw [mem_closedBall] at hγ
    rw [mem_ball]
    linarith
  obtain ⟨T, hTmem⟩ : ∃ T : Finset Γ, ∀ γ : Γ, γ ∈ T ↔ ‖(γ : Cn n)‖ ≤ r + 1 :=
    ⟨hfin.toFinset, fun γ ↦ hfin.mem_toFinset.trans mem_closedBall_zero_iff⟩
  -- the remainder of the limit sum
  have hVtail : ‖∑' γ, V γ - ∑ γ ∈ T, V γ‖ ≤ ε / 4 := by
    refine norm_tsum_sub_sum_le (by positivity) (hr₀ r hr0 _ hΓrel) hVsum (fun γ hγ ↦ ?_)
      hVbound
    have h2 : ¬ ‖(γ : Cn n)‖ ≤ r + 1 := fun h ↦ hγ ((hTmem _).2 h)
    linarith
  have hsum : Tendsto (fun j ↦ ∑ γ ∈ T, g γ j) atTop (𝓝 (∑ γ ∈ T, V γ)) :=
    tendsto_finsetSum _ fun γ _ ↦ hgV γ
  obtain ⟨η, hη0, hη1, hη3⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ δ / 3 :=
    ⟨min (δ / 3) 1, lt_min (by positivity) one_pos, min_le_right _ _, min_le_left _ _⟩
  have hclose : ∀ᶠ j in atTop, ∀ γ ∈ T, (y γ j ∈ range (p j) ∧ dist (y γ j) γ < η) ∧
      ∀ x, p j x = y γ j → v j x = g γ j := by
    refine T.eventually_all.2 fun γ _ ↦ ?_
    exact ((hy γ).and (Metric.tendsto_nhds.1 (hyt γ) η hη0)).and (hg γ)
  filter_upwards [hv, hclose, hΓ r η (by linarith) hη0, Metric.tendsto_nhds.1 hsum (ε / 4)
    (by positivity)] with j hvj hj hconv hjsum
  obtain ⟨s, hsT, hfar⟩ := exists_finset_sum_eq (p j) (hp j) (hsep j) hΓsep T hTmem
    (fun γ ↦ y γ j) (v j) (fun γ ↦ g γ j) hη1 hη3 hj hconv.2
  have hvsum : Summable (v j) := by
    refine Summable.of_eNorm (ne_top_of_le_ne_top (b := (B : ℝ≥0∞)) ENNReal.coe_ne_top ?_)
    refine le_trans (tsum_le_tsum fun x ↦ ?_) (hB _ (hrel j) z)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hvj x)
  have hvtail : ‖∑' x, v j x - ∑ x ∈ s, v j x‖ ≤ ε / 4 := by
    refine norm_tsum_sub_sum_le (by positivity) (hr₀ r hr0 _ (hrel j)) hvsum hfar fun x ↦ ?_
    rw [hWz, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hvj x)
  rw [hsT] at hvtail
  rw [dist_eq_norm] at hjsum ⊢
  have h1 := norm_sub_le_norm_sub_add_norm_sub (∑' x, v j x) (∑ γ ∈ T, g γ j) (∑' γ, V γ)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (∑ γ ∈ T, g γ j) (∑ γ ∈ T, V γ) (∑' γ, V γ)
  rw [norm_sub_rev (∑ γ ∈ T, V γ)] at h2
  linarith

/-- The reproducing formula truncated to a ball defines an entire function. -/
theorem exists_differentiable_eq_setIntegral {φ : Cn n → ℝ} (hφ : IsWeight m M φ) {f : Cn n → ℂ}
    (hf : Continuous f) (R : ℝ) :
    ∃ g : Cn n → ℂ, Differentiable ℂ g ∧ ∀ w,
      g w = ∫ z in ball 0 R, f z * conj (fockKernel φ z w) * (Real.exp (-2 * φ z) : ℂ) := by
  set u : Cn n → ℂ := fun z ↦ f z * (Real.exp (-φ z) : ℂ) with hu
  have huc : Continuous u :=
    hf.mul (continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg))
  have hmem : MemLp ((ball (0 : Cn n) R).indicator u) 2 volume := by
    rw [memLp_indicator_iff_restrict
      (measurableSet_ball (x := (0 : Cn n)) (ε := R)).nullMeasurableSet]
    have : IsFiniteMeasure ((volume : Measure (Cn n)).restrict (ball (0 : Cn n) R)) :=
      isFiniteMeasure_restrict.2
        (measure_ball_lt_top (μ := (volume : Measure (Cn n))) (x := 0) (r := R)).ne
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Cn n) R).exists_bound_of_continuousOn
      huc.continuousOn
    exact MemLp.of_bound huc.aestronglyMeasurable B
      (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ hB z (ball_subset_closedBall hz))
  set h := hmem.toLp _ with hh
  set V := fockSubmodule φ
  have : CompleteSpace V := (isClosed_fockSubmodule hφ).completeSpace_coe
  obtain ⟨g, hg, hgu⟩ := (V.starProjection_apply_mem h : V.starProjection h ∈ V)
  have hg2 : MemFock φ 2 g :=
    memFock_two_of_memLp hφ.continuous hg ((Lp.memLp (V.starProjection h)).ae_eq hgu)
  refine ⟨g, hg, fun w ↦ ?_⟩
  have hk : kerLp hφ w ∈ V :=
    ⟨fun z ↦ fockKernel φ z w, differentiable_fockKernel hφ w, coeFn_kerLp hφ w⟩
  rw [← inner_kerLp hφ hg2 hgu w, ← V.inner_starProjection_left_eq_right,
    V.starProjection_eq_self_iff.2 hk, L2.inner_def, ← integral_indicator measurableSet_ball]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_kerLp hφ w, hmem.coeFn_toLp] with z h1 h2
  rw [h1, hh, h2]
  by_cases hz : z ∈ ball (0 : Cn n) R
  swap
  · simp [hz]
  rw [indicator_of_mem hz, indicator_of_mem hz, hu, RCLike.inner_apply,
    show -2 * φ z = -φ z + -φ z by ring, Real.exp_add, map_mul, conj_ofReal, ofReal_mul]
  ring

/-- A bound of an integral over a set from a pointwise bound of the weighted integrand. -/
private theorem norm_setIntegral_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) {F : X → ℂ} (hF : IntegrableOn F s μ) {c : ℝ} (hc : 0 ≤ c)
    {G : X → ℝ} (hG : Integrable G μ) (hG0 : ∀ z, 0 ≤ G z) (h : ∀ z ∈ s, ‖F z‖ * c ≤ G z) :
    ‖∫ z in s, F z ∂μ‖ * c ≤ ∫ z, G z ∂μ :=
  calc ‖∫ z in s, F z ∂μ‖ * c ≤ (∫ z in s, ‖F z‖ ∂μ) * c :=
        mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) hc
    _ = ∫ z in s, ‖F z‖ * c ∂μ := (integral_mul_const _ _).symm
    _ ≤ ∫ z in s, G z ∂μ := setIntegral_mono_on (hF.norm.mul_const _) hG.integrableOn hs h
    _ ≤ ∫ z, G z ∂μ := setIntegral_le_integral hG (Eventually.of_forall hG0)

/-- Truncated reproducing formula: a function of `A^∞_φ` on a large ball is approximated on the
ball of half the radius by functions of `A^∞_φ` with a uniformly controlled norm. -/
theorem exists_truncation (n : ℕ) {m : ℝ} (hm : 0 < m) (M : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ φ : Cn n → ℝ, IsWeight m M φ → ∀ f : Cn n → ℂ,
      Differentiable ℂ f → ∀ R S : ℝ, 4 ≤ R → (∀ z ∈ ball (0 : Cn n) R,
        ‖f z‖ * Real.exp (-φ z) ≤ S) →
      ∃ g : Cn n → ℂ, Differentiable ℂ g ∧ (∀ w, ‖g w‖ * Real.exp (-φ w) ≤ C * S) ∧
        ∀ w : Cn n, ‖w‖ ≤ R / 2 → ‖f w - g w‖ * Real.exp (-φ w) ≤ C * S * Real.exp (-c * R) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h1⟩ := exists_normKernel_bounds n hm M
  obtain ⟨c₂, C₂, hc₂, hC₂, h2⟩ := exists_approx_reproducing n hm M
  set I₁ : ℝ := ∫ z : Cn n, Real.exp (-c₁ * ‖z‖) with hI₁
  set I₂ : ℝ := ∫ z : Cn n, Real.exp (-(c₁ / 2) * ‖z‖) with hI₂
  have hI₂0 : 0 ≤ I₂ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hint : ∀ a : ℝ, 0 < a → ∀ w : Cn n,
      Integrable fun z : Cn n ↦ Real.exp (-a * ‖z - w‖) := fun a ha w ↦
    (TauCeti.integrable_exp_neg_mul_norm (volume : Measure (Cn n)) ha).comp_sub_right w |>.congr
      (Eventually.of_forall fun z ↦ by simp only [neg_mul])
  refine ⟨min (c₂ / 2) (c₁ / 4), C₁ * I₁ + C₂ + C₁ * I₂ + 1, lt_min (half_pos hc₂) (by positivity),
    by positivity, fun φ hφ f hf R S hR hS ↦ ?_⟩
  have hS0 : 0 ≤ S := le_trans (by positivity) (hS 0 (mem_ball_self (by linarith)))
  obtain ⟨g, hg, hgf⟩ := exists_differentiable_eq_setIntegral hφ hf.continuous R
  set F : Cn n → Cn n → ℂ := fun w z ↦
    f z * conj (fockKernel φ z w) * (Real.exp (-2 * φ z) : ℂ) with hF
  -- pointwise bound of the integrand
  have hFb : ∀ w z, z ∈ ball (0 : Cn n) R →
      ‖F w z‖ * Real.exp (-φ w) ≤ S * (C₁ * Real.exp (-c₁ * ‖z - w‖)) := by
    intro w z hz
    have e : ‖F w z‖ * Real.exp (-φ w) = (‖f z‖ * Real.exp (-φ z)) * ‖normKernel φ z w‖ := by
      rw [hF, norm_normKernel]
      simp only [norm_mul, RCLike.norm_conj, Complex.norm_of_nonneg (Real.exp_pos _).le]
      rw [show -2 * φ z = -φ z + -φ z by ring,
        show -φ z - φ w = -φ z + -φ w by ring, Real.exp_add, Real.exp_add]
      ring
    rw [e]
    exact mul_le_mul (hS z hz) ((h1 φ hφ).2 z w) (norm_nonneg _) hS0
  have hFint : ∀ w, IntegrableOn (F w) (ball (0 : Cn n) R) := by
    intro w
    refine Integrable.mono' (g := fun z ↦ S * (C₁ * Real.exp (-c₁ * ‖z - w‖)) * Real.exp (φ w))
      (((hint c₁ hc₁ w).const_mul C₁ |>.const_mul S |>.mul_const _).integrableOn) ?_ ?_
    · have hK : Continuous fun z ↦ fockKernel φ z w := (differentiable_fockKernel hφ w).continuous
      exact ((hf.continuous.mul (continuous_conj.comp hK)).mul (continuous_ofReal.comp
        (Real.continuous_exp.comp (hφ.continuous.const_mul _)))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
      have h := mul_le_mul_of_nonneg_right (hFb w z hz) (Real.exp_pos (φ w)).le
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
  -- bound of the integrals over parts of the ball
  have hsetb : ∀ w (s : Set (Cn n)), MeasurableSet s → s ⊆ ball 0 R → ∀ G : Cn n → ℝ,
      Integrable G → (∀ z, 0 ≤ G z) → (∀ z ∈ s, ‖F w z‖ * Real.exp (-φ w) ≤ G z) →
        ‖∫ z in s, F w z‖ * Real.exp (-φ w) ≤ ∫ z, G z :=
    fun w s hs hsR G hG hG0 hle ↦
      norm_setIntegral_mul_le hs ((hFint w).mono_set hsR) (Real.exp_pos _).le hG hG0 hle
  refine ⟨g, hg, fun w ↦ ?_, fun w hw ↦ ?_⟩
  · rw [hgf]
    have h := hsetb w _ measurableSet_ball subset_rfl
      (fun z ↦ S * (C₁ * Real.exp (-c₁ * ‖z - w‖))) (((hint c₁ hc₁ w).const_mul C₁).const_mul S)
      (fun z ↦ by positivity) (fun z hz ↦ hFb w z hz)
    rw [integral_const_mul, integral_const_mul,
      integral_sub_right_eq_self (fun z : Cn n ↦ Real.exp (-c₁ * ‖z‖)) w, ← hI₁] at h
    refine h.trans ?_
    have : 0 ≤ (C₂ + C₁ * I₂ + 1) * S := by positivity
    nlinarith
  · have hsub : ball w (R / 2) ⊆ ball (0 : Cn n) R :=
      ball_subset_ball' (by rw [dist_zero_right]; linarith)
    have hA := h2 φ hφ f hf w (R / 2) S (by linarith) fun z hz ↦ hS z (hsub hz)
    have hB := hsetb w (ball 0 R \ ball w (R / 2)) (measurableSet_ball.diff measurableSet_ball)
      sdiff_subset (fun z ↦ S * C₁ * Real.exp (-(c₁ / 4) * R) * Real.exp (-(c₁ / 2) * ‖z - w‖))
      ((hint _ (half_pos hc₁) w).const_mul _) (fun z ↦ by positivity) (fun z hz ↦ by
        refine (hFb w z hz.1).trans ?_
        have h3 : R / 2 ≤ ‖z - w‖ := by
          have := hz.2
          rwa [mem_ball, not_lt, dist_eq_norm] at this
        have h4 : Real.exp (-c₁ * ‖z - w‖) ≤
            Real.exp (-(c₁ / 4) * R) * Real.exp (-(c₁ / 2) * ‖z - w‖) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith
        calc S * (C₁ * Real.exp (-c₁ * ‖z - w‖))
            ≤ S * (C₁ * (Real.exp (-(c₁ / 4) * R) * Real.exp (-(c₁ / 2) * ‖z - w‖))) := by gcongr
          _ = _ := by ring)
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun z : Cn n ↦ Real.exp (-(c₁ / 2) * ‖z‖)) w, ← hI₂] at hB
    have hsplit : ∫ z in ball 0 R, F w z =
        (∫ z in ball w (R / 2), F w z) + ∫ z in ball 0 R \ ball w (R / 2), F w z := by
      have h := integral_inter_add_sdiff (measurableSet_ball (x := w) (ε := R / 2)) (hFint w)
      rw [inter_eq_right.2 hsub] at h
      exact h.symm
    have htri : ‖f w - g w‖ ≤ ‖f w - ∫ z in ball w (R / 2), F w z‖ +
        ‖∫ z in ball 0 R \ ball w (R / 2), F w z‖ := by
      rw [hgf, hsplit, ← sub_sub]
      exact norm_sub_le _ _
    have e1 : Real.exp (-c₂ * (R / 2)) ≤ Real.exp (-min (c₂ / 2) (c₁ / 4) * R) := by
      rw [Real.exp_le_exp]
      have := min_le_left (c₂ / 2) (c₁ / 4)
      nlinarith
    have e2 : Real.exp (-(c₁ / 4) * R) ≤ Real.exp (-min (c₂ / 2) (c₁ / 4) * R) := by
      rw [Real.exp_le_exp]
      have := min_le_right (c₂ / 2) (c₁ / 4)
      nlinarith
    refine (mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le).trans ?_
    rw [add_mul]
    have hB' : ‖∫ z in ball 0 R \ ball w (R / 2), F w z‖ * Real.exp (-φ w) ≤
        S * C₁ * Real.exp (-min (c₂ / 2) (c₁ / 4) * R) * I₂ :=
      hB.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (by positivity)) hI₂0)
    refine (add_le_add (hA.trans (mul_le_mul_of_nonneg_left e1 (by positivity))) hB').trans ?_
    have : 0 ≤ (C₁ * I₁ + 1) * S * Real.exp (-min (c₂ / 2) (c₁ / 4) * R) := by positivity
    nlinarith

end SD
