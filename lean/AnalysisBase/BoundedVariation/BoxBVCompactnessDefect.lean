/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVCompactnessDefectFaces
import AnalysisBase.BoundedVariation.BoxBVCompactnessDefectLsc

/-!
# Compactness for `HasBoxBV`, without hypothesis on the limit: the endpoint defect

`hasBoxBV_compactness_limit` shows that the limit of a bounded `HasBoxBV` sequence is `HasBoxBV`.
This file combines it with the endpoint defect of `BoxBVCompactnessFaces`, which needed that fact
as a hypothesis, and with the one-sided analysis of `BoxBVCompactnessDefectFaces`.

* `boxBV_limit_identification`: a weak-star limit `σ` of the time measures of a `HasBoxBV` sequence
  with `L¹` limit `v` satisfies `∫ φ dσ = -∫ v ∂ₜφ` for tests vanishing at the time faces.
* `hasBoxBV_compactness_defect`: **the compactness theorem for `HasBoxBV`, unconditional.**
  Subsequence, limit `v` that is `HasBoxBV` with the weak limit of the gradients as gradient,
  `L¹` convergence, weak-star limit `σ` of the time measures on the closed cylinder; `σ` does not
  charge the lateral boundary, its restriction to the open cylinder is the time measure of `v`,
  and the endpoint defect relations at both faces. With the face statements as implications
  whose hypotheses are on the whole sequence of time measures:
  * if `sup_j |τⱼ|((T - δ, T) × Ω) → 0` as `δ → 0`, then `∫ uEndₖ f → ∫ vEnd f`;
  * if the negative parts are uniformly small near `T`, then `∫ vEnd f ≤ lim ∫ uEndₖ f` (`f ≥ 0`);
  * if the positive parts are uniformly small near `T`, then `lim ∫ uEndₖ f ≤ ∫ vEnd f` (`f ≥ 0`);
  and at `t = 0` the two-sided statement and, for `f ≥ 0`, `lim ∫ u0ₖ f ≤ ∫ v0 f` under uniformly
  small negative parts near `0` and `∫ v0 f ≤ lim ∫ u0ₖ f` under uniformly small positive parts.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

section Identification

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ}
  {u : ℕ → ℝ × (Fin N → ℝ) → ℝ} {g : ℕ → ℝ × (Fin N → ℝ) → Fin N → ℝ}
  {τ : ℕ → SignedMeasure (ℝ × (Fin N → ℝ))} {u0 uEnd : ℕ → (Fin N → ℝ) → ℝ}
  {uLat : ℕ → ℝ × (Fin N → ℝ) → ℝ} {v : ℝ × (Fin N → ℝ) → ℝ}
  {σ : SignedMeasure (ℝ × (Fin N → ℝ))}

/-- **Identification of the weak-star limit of the time measures.** If `uₖ` are `HasBoxBV`,
`uₖ → v` in `L¹(Q_T)` and `τₖ → σ` weakly-star against continuous functions, then
`∫ φ dσ = -∫ v ∂ₜφ` for every `C¹` test vanishing at both time faces. -/
theorem boxBV_limit_identification
    (h : ∀ k, HasBoxBV a b T (u k) (g k) (τ k) (u0 k) (uEnd k) (uLat k))
    (hv : Integrable v (boxCylinderMeasure a b T))
    (hL1 : Tendsto (fun k => ∫ z, |u k z - v z| ∂boxCylinderMeasure a b T) atTop (𝓝 0))
    (hw : ∀ f : ℝ × (Fin N → ℝ) → ℝ, Continuous f →
      Tendsto (fun n => ∫ᵛ z, f z ∂•(τ n)) atTop (𝓝 (∫ᵛ z, f z ∂•σ))) :
    ∀ φ : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ 1 φ → (∀ x, φ (0, x) = 0) → (∀ x, φ (T, x) = 0) →
      ∫ᵛ z, φ z ∂•σ = -∫ z, v z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T := by
  intro φ hφ h0 hT'
  have h1 := hw φ hφ.continuous
  have hd : Continuous fun z => fderiv ℝ φ z ((1 : ℝ), (0 : Fin N → ℝ)) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ := boxCylinder_ae_bound (a := a) (b := b) (T := T) hd
  have h2 := tendsto_integral_mul_of_L1 (fun n => (h n).integrable_u) hv
    hd.aestronglyMeasurable hM hL1
  have h3 : ∀ n, ∫ᵛ z, φ z ∂•(τ n) =
      -∫ z, u n z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T := fun n => by
    have := (h n).time_weak hφ h0 hT'
    linarith
  simp only [h3] at h1
  exact tendsto_nhds_unique h1 h2.neg

end Identification

section Main

open AnalysisBase.Lp

variable {n : ℕ} {a b : Fin (n + 1) → ℝ} {T : ℝ}

/-- **Compactness for `HasBoxBV`, unconditional, with the endpoint defect.** Let `uₖ` be `HasBoxBV`
on the box cylinder `(0,T) × ∏ (aᵢ, bᵢ)` with `∫|uₖ| + |τₖ|(Q) ≤ M` and `‖∇uₖ‖_{L^p} ≤ Mg`,
`1 < p < ∞`. There are a subsequence `k`, a function `v` with gradient `hg`, time measure `τv`,
traces `v0`, `vEnd`, `vLat`, and a finite signed measure `σ` on the closed cylinder such that

* `v` is `HasBoxBV a b T v hg τv v0 vEnd vLat`;
* `uₖ → v` in `L¹(Q_T)`, and `∂ᵢuₖ ⇀ hgᵢ` against every weight `w ∈ L^{p'}(Q_T)`;
* `τₖ → σ` weakly-star against continuous functions on the closed cylinder; `σ` does not charge
  `(0,T) × (ℝᴺ ∖ Ω)`, and `σ` restricted to the open cylinder is `τv`;
* for every `C¹` function `f` of the space variable,
  `∫ uEndₖ f → ∫ vEnd f + ∫ 1_{t=T} f dσ` and `∫ u0ₖ f → ∫ v0 f - ∫ 1_{t=0} f dσ`;
* (terminal face, uniform smallness near `T` of the whole sequence `τⱼ`) if
  `sup_j |τⱼ|((T - δ, ∞) × ℝᴺ) → 0` as `δ → 0`, then `∫ uEndₖ f → ∫ vEnd f` for every `C¹` `f`;
  if only the negative parts `τⱼ⁻` are uniformly small (`τⱼ A ≥ -ε` for every measurable `A`
  in the layer), then `∫ vEnd f ≤ L` whenever
  `∫ uEndₖ f → L`, for `f ≥ 0` on the closed box; if only the positive parts are, then
  `L ≤ ∫ vEnd f`;
* (initial face) likewise with `(-∞, δ)`: under uniformly small `|τⱼ|`, `∫ u0ₖ f → ∫ v0 f`; under
  uniformly small negative parts, `L ≤ ∫ v0 f`; under uniformly small positive parts,
  `∫ v0 f ≤ L`, where `∫ u0ₖ f → L`, for `f ≥ 0`.

* (lower semicontinuity) if `|τⱼ|(Q) ≤ C` for infinitely many `j` of the subsequence then
  `|τv|(Q) ≤ C`, where `τv` is the time measure of `v`;

Nothing is assumed about `v`. -/
theorem hasBoxBV_compactness_defect {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hlt : ∀ i, a i < b i) (hT : 0 < T)
    {u : ℕ → ℝ × (Fin (n + 1) → ℝ) → ℝ} {g : ℕ → ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {τ : ℕ → SignedMeasure (ℝ × (Fin (n + 1) → ℝ))} {u0 uEnd : ℕ → (Fin (n + 1) → ℝ) → ℝ}
    {uLat : ℕ → ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (h : ∀ k, HasBoxBV a b T (u k) (g k) (τ k) (u0 k) (uEnd k) (uLat k)) {M : ℝ}
    (hM : ∀ k, (∫ z, |u k z| ∂boxCylinderMeasure a b T) + ((τ k).variation univ).toReal ≤ M)
    (hgp : ∀ k, MemLp (fun z => (WithLp.toLp 2 (g k z) : EuclideanSpace ℝ (Fin (n + 1)))) p
      (boxCylinderMeasure a b T)) {Mg : ℝ}
    (hMg : ∀ k, eLpNorm (fun z => (WithLp.toLp 2 (g k z) : EuclideanSpace ℝ (Fin (n + 1)))) p
      (boxCylinderMeasure a b T) ≤ ENNReal.ofReal Mg) :
    ∃ (k : ℕ → ℕ) (v : ℝ × (Fin (n + 1) → ℝ) → ℝ)
      (hg : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
      (τv : SignedMeasure (ℝ × (Fin (n + 1) → ℝ))) (v0 vEnd : (Fin (n + 1) → ℝ) → ℝ)
      (vLat : ℝ × (Fin (n + 1) → ℝ) → ℝ) (σ : SignedMeasure (ℝ × (Fin (n + 1) → ℝ))),
      StrictMono k ∧ HasBoxBV a b T v hg τv v0 vEnd vLat ∧
      Tendsto (fun m => ∫ z, |u (k m) z - v z| ∂boxCylinderMeasure a b T) atTop (𝓝 0) ∧
      (∀ i (w : ℝ × (Fin (n + 1) → ℝ) → ℝ),
        MemLp w (ENNReal.conjExponent p) (boxCylinderMeasure a b T) →
        Tendsto (fun m => ∫ z, g (k m) z i * w z ∂boxCylinderMeasure a b T) atTop
          (𝓝 (∫ z, hg z i * w z ∂boxCylinderMeasure a b T))) ∧
      σ.variation (closedBoxCylinder a b T)ᶜ = 0 ∧
      (∀ f : ℝ × (Fin (n + 1) → ℝ) → ℝ, Continuous f →
        Tendsto (fun m => ∫ᵛ z, f z ∂•(τ (k m))) atTop (𝓝 (∫ᵛ z, f z ∂•σ))) ∧
      σ.variation (Ioo 0 T ×ˢ (boxOpen a b)ᶜ) = 0 ∧
      signedRestrict (boxCylinder a b T) σ = τv ∧
      (∀ f : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ 1 f →
        Tendsto (fun m => ∫ x, uEnd (k m) x * f x ∂boxMeasure a b) atTop
          (𝓝 ((∫ x, vEnd x * f x ∂boxMeasure a b) +
            ∫ᵛ z, ({T} ×ˢ (univ : Set (Fin (n + 1) → ℝ))).indicator (fun z => f z.2) z ∂•σ))) ∧
      (∀ f : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ 1 f →
        Tendsto (fun m => ∫ x, u0 (k m) x * f x ∂boxMeasure a b) atTop
          (𝓝 ((∫ x, v0 x * f x ∂boxMeasure a b) -
            ∫ᵛ z, ({0} ×ˢ (univ : Set (Fin (n + 1) → ℝ))).indicator (fun z => f z.2) z ∂•σ))) ∧
      ((∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ j,
          (τ j).variation.real (Ioi (T - δ) ×ˢ (univ : Set (Fin (n + 1) → ℝ))) ≤ ε) →
        ∀ f : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ 1 f →
          Tendsto (fun m => ∫ x, uEnd (k m) x * f x ∂boxMeasure a b) atTop
            (𝓝 (∫ x, vEnd x * f x ∂boxMeasure a b))) ∧
      ((∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ j, ∀ A : Set (ℝ × (Fin (n + 1) → ℝ)),
          MeasurableSet A → A ⊆ Ioi (T - δ) ×ˢ (univ : Set (Fin (n + 1) → ℝ)) → -ε ≤ τ j A) →
        ∀ f : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ 1 f → (∀ y ∈ Icc a b, 0 ≤ f y) → ∀ L : ℝ,
          Tendsto (fun m => ∫ x, uEnd (k m) x * f x ∂boxMeasure a b) atTop (𝓝 L) →
            ∫ x, vEnd x * f x ∂boxMeasure a b ≤ L) ∧
      ((∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ j, ∀ A : Set (ℝ × (Fin (n + 1) → ℝ)),
          MeasurableSet A → A ⊆ Ioi (T - δ) ×ˢ (univ : Set (Fin (n + 1) → ℝ)) → τ j A ≤ ε) →
        ∀ f : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ 1 f → (∀ y ∈ Icc a b, 0 ≤ f y) → ∀ L : ℝ,
          Tendsto (fun m => ∫ x, uEnd (k m) x * f x ∂boxMeasure a b) atTop (𝓝 L) →
            L ≤ ∫ x, vEnd x * f x ∂boxMeasure a b) ∧
      ((∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ j,
          (τ j).variation.real (Iio δ ×ˢ (univ : Set (Fin (n + 1) → ℝ))) ≤ ε) →
        ∀ f : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ 1 f →
          Tendsto (fun m => ∫ x, u0 (k m) x * f x ∂boxMeasure a b) atTop
            (𝓝 (∫ x, v0 x * f x ∂boxMeasure a b))) ∧
      ((∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ j, ∀ A : Set (ℝ × (Fin (n + 1) → ℝ)),
          MeasurableSet A → A ⊆ Iio δ ×ˢ (univ : Set (Fin (n + 1) → ℝ)) → -ε ≤ τ j A) →
        ∀ f : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ 1 f → (∀ y ∈ Icc a b, 0 ≤ f y) → ∀ L : ℝ,
          Tendsto (fun m => ∫ x, u0 (k m) x * f x ∂boxMeasure a b) atTop (𝓝 L) →
            L ≤ ∫ x, v0 x * f x ∂boxMeasure a b) ∧
      ((∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ j, ∀ A : Set (ℝ × (Fin (n + 1) → ℝ)),
          MeasurableSet A → A ⊆ Iio δ ×ˢ (univ : Set (Fin (n + 1) → ℝ)) → τ j A ≤ ε) →
        ∀ f : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ 1 f → (∀ y ∈ Icc a b, 0 ≤ f y) → ∀ L : ℝ,
          Tendsto (fun m => ∫ x, u0 (k m) x * f x ∂boxMeasure a b) atTop (𝓝 L) →
            ∫ x, v0 x * f x ∂boxMeasure a b ≤ L) ∧
      (∀ C : ℝ, (∃ᶠ m in atTop, ((τ (k m)).variation univ).toReal ≤ C) →
        (τv.variation univ).toReal ≤ C) := by
  have hab : a ≤ b := fun i => (hlt i).le
  obtain ⟨k0, v, hg, τv, v0, vEnd, vLat, hk0, hv, hL1, hweak⟩ :=
    hasBoxBV_compactness_limit hp hp_top hlt hT h hM hgp hMg
  have hC : ∀ m, ((τ (k0 m)).variation univ).toReal ≤ M := fun m => by
    have h1 := hM (k0 m)
    have h2 : 0 ≤ ∫ z, |u (k0 m) z| ∂boxCylinderMeasure a b T :=
      integral_nonneg fun _ => abs_nonneg _
    linarith
  obtain ⟨k1, σ, hk1, hσ, hw, hlat, hres, hterm, hinit⟩ :=
    boxBV_endpoint_defect_faces hab hT (fun m => h (k0 m)) hC hv hL1
  have hid := boxBV_limit_identification (fun m => h (k0 (k1 m))) hv.integrable_u
    (hL1.comp hk1.tendsto_atTop) hw
  have hc : ∀ m, (τ (k0 (k1 m))).variation (closedBoxCylinder a b T)ᶜ = 0 := fun m =>
    measure_mono_null (compl_subset_compl.2 boxCylinder_subset_closed)
      (h (k0 (k1 m))).variation_compl_eq_zero
  -- the faces
  have hFT : ∀ f : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ 1 f →
      ∀ L : ℝ, Tendsto (fun m => ∫ x, uEnd (k0 (k1 m)) x * f x ∂boxMeasure a b) atTop (𝓝 L) →
        L = (∫ x, vEnd x * f x ∂boxMeasure a b) +
          ∫ᵛ z, ({T} ×ˢ (univ : Set (Fin (n + 1) → ℝ))).indicator (fun z => f z.2) z ∂•σ :=
    fun f hf L hL => tendsto_nhds_unique hL (hterm f hf)
  have hF0 : ∀ f : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ 1 f →
      ∀ L : ℝ, Tendsto (fun m => ∫ x, u0 (k0 (k1 m)) x * f x ∂boxMeasure a b) atTop (𝓝 L) →
        L = (∫ x, v0 x * f x ∂boxMeasure a b) -
          ∫ᵛ z, ({0} ×ˢ (univ : Set (Fin (n + 1) → ℝ))).indicator (fun z => f z.2) z ∂•σ :=
    fun f hf L hL => tendsto_nhds_unique hL (hinit f hf)
  refine ⟨fun m => k0 (k1 m), v, hg, τv, v0, vEnd, vLat, σ, hk0.comp hk1, hv,
    hL1.comp hk1.tendsto_atTop,
    fun i w hwq => (hweak i w hwq).comp hk1.tendsto_atTop, hσ, hw,
    hlat, hres, hterm, hinit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hsmall f hf
    have hz := faceT_eq_zero_of_small hT hv hid hσ hc hw (fun ε hε => by
      obtain ⟨δ, hδ, hj⟩ := hsmall ε hε
      exact ⟨δ, hδ, fun m => hj _⟩) hf.continuous
    have := hterm f hf
    rwa [hz, add_zero] at this
  · intro hsmall f hf hf0 L hL
    have hz := faceT_nonneg_of_negPart_small hT hv hid hσ hc hw (fun ε hε => by
      obtain ⟨δ, hδ, hj⟩ := hsmall ε hε
      exact ⟨δ, hδ, fun m => hj _⟩) hf.continuous hf0
    rw [hFT f hf L hL]
    linarith
  · intro hsmall f hf hf0 L hL
    have hz := faceT_nonpos_of_posPart_small hT hv hid hσ hc hw (fun ε hε => by
      obtain ⟨δ, hδ, hj⟩ := hsmall ε hε
      exact ⟨δ, hδ, fun m => hj _⟩) hf.continuous hf0
    rw [hFT f hf L hL]
    linarith
  · intro hsmall f hf
    have hz := face0_eq_zero_of_small hT hv hid hσ hc hw (fun ε hε => by
      obtain ⟨δ, hδ, hj⟩ := hsmall ε hε
      exact ⟨δ, hδ, fun m => hj _⟩) hf.continuous
    have := hinit f hf
    rwa [hz, sub_zero] at this
  · intro hsmall f hf hf0 L hL
    have hz := face0_nonneg_of_negPart_small hT hv hid hσ hc hw (fun ε hε => by
      obtain ⟨δ, hδ, hj⟩ := hsmall ε hε
      exact ⟨δ, hδ, fun m => hj _⟩) hf.continuous hf0
    rw [hF0 f hf L hL]
    linarith
  · intro hsmall f hf hf0 L hL
    have hz := face0_nonpos_of_posPart_small hT hv hid hσ hc hw (fun ε hε => by
      obtain ⟨δ, hδ, hj⟩ := hsmall ε hε
      exact ⟨δ, hδ, fun m => hj _⟩) hf.continuous hf0
    rw [hF0 f hf L hL]
    linarith
  · intro C hC
    have h1 := variation_real_le_of_weakStar hw hC
    have h2 : (τv.variation univ).toReal ≤ (σ.variation univ).toReal := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
      rw [← hres]
      exact variation_signedRestrict_le σ
    exact h2.trans h1

end Main

end

end AnalysisBase.BoundedVariation
