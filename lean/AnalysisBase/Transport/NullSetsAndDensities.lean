/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Null Sets and Densities

Three small measure-theoretic results on absolute continuity, used to pass from absolutely
continuous time marginals to statements about paths.

* `map_absolutelyContinuous_of_lipschitzOn_inverse`: if `ν ≪ volume` on
  `E = EuclideanSpace ℝ (Fin d)` and `Φ` is measurable with a left inverse `Ψ` that is Lipschitz
  on `Φ '' S`, for a set `S` of full `ν`-measure, then `Φ_# ν ≪ volume`. The proof uses that
  Lipschitz maps do not increase the `d`-dimensional Hausdorff measure by more than `K ^ d`, and
  that `μH[d]` and Lebesgue measure are both Haar measures on `E` (so have the same null sets).
* `exists_jointDensity`: a Markov kernel `κ : α → ℝ` of absolutely continuous measures carried
  by `[c, d]` has a jointly measurable density (Doob's measurable version of the Radon–Nikodym
  derivative; Mathlib's `ProbabilityTheory.Kernel.rnDeriv`).
* `ae_ae_notMem_of_null`: occupation times (Tonelli on `η ⊗ dt`): if for almost every time `t`
  the set of `ω` with `(γ ω t, t) ∈ N` is `η`-null, then for `η`-almost every `ω` the set of times
  `t ∈ [0, T]` with `(γ ω t, t) ∈ N` is Lebesgue-null.
  `ae_marginal_null` and `ae_ae_notMem_of_marginal` give the corollary for marginals with a jointly
  measurable density.

Sources: Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, Section 3.3
(Lipschitz maps and Hausdorff measure); Dellacherie and Meyer, *Probabilities and Potential A*,
Chapter V (measurable Radon–Nikodym derivatives); Folland, *Real Analysis*, Theorem 2.37
(Tonelli). Theorem numbers not confirmed against the books.
-/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace AnalysisBase.Transport

section Pushforward

/-- **Pushforward by a map with a Lipschitz left inverse.** If `ν ≪ volume`, `Φ` is measurable
and `Ψ` is a left inverse of `Φ` on a set `S` of full `ν`-measure that is `K`-Lipschitz on
`Φ '' S`, then `Φ_# ν ≪ volume`. Here `Ψ` is only Lipschitz on `Φ '' S`, not globally. -/
theorem map_absolutelyContinuous_of_lipschitzOn_inverse {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν ≪ volume)
    {Φ Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : Measurable Φ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : ν Sᶜ = 0) {K : NNReal}
    (hΨ : LipschitzOnWith K Ψ (Φ '' S)) (hinv : ∀ x ∈ S, Ψ (Φ x) = x) :
    ν.map Φ ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [Measure.map_apply hΦ hN]
  have hHN : μH[(d : ℝ)] N = 0 := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
    have habs : (μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin d))) ≪ volume := by
      have := Measure.absolutelyContinuous_isAddHaarMeasure
        (μ := (μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin d)))) volume
      exact this
    exact habs hN0
  have hsub : Φ ⁻¹' N ∩ S ⊆ Ψ '' (N ∩ Φ '' S) := by
    rintro x ⟨hxN, hxS⟩
    exact ⟨Φ x, ⟨hxN, x, hxS, rfl⟩, hinv x hxS⟩
  have himg : μH[(d : ℝ)] (Ψ '' (N ∩ Φ '' S)) = 0 := by
    have h1 := (hΨ.mono (inter_subset_right (s := N))).hausdorffMeasure_image_le
      (d := (d : ℝ)) (Nat.cast_nonneg d)
    have h2 : μH[(d : ℝ)] (N ∩ Φ '' S) = 0 := measure_mono_null inter_subset_left hHN
    rw [h2, mul_zero] at h1
    exact le_antisymm h1 bot_le
  have hvol : volume (Ψ '' (N ∩ Φ '' S)) = 0 := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
    have habs : (volume : Measure (EuclideanSpace ℝ (Fin d))) ≪ μH[(d : ℝ)] := by
      have := Measure.absolutelyContinuous_isAddHaarMeasure
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin d)))
      exact this
    exact habs himg
  have hnull : ν (Φ ⁻¹' N ∩ S) = 0 := hν (measure_mono_null hsub hvol)
  refine le_antisymm ?_ bot_le
  calc ν (Φ ⁻¹' N) ≤ ν (Φ ⁻¹' N ∩ S) + ν Sᶜ := by
        refine (measure_mono ?_).trans (measure_union_le _ _)
        intro x hx
        by_cases hxS : x ∈ S
        · exact Or.inl ⟨hx, hxS⟩
        · exact Or.inr hxS
    _ = 0 := by rw [hnull, hS, add_zero]

end Pushforward

section JointDensity

/-- **Jointly measurable density.** Let `κ : Kernel α ℝ` be Markov, with `κ a ≪ volume` and
`κ a ([c,d]ᶜ) = 0` for all `a`. Then there is `f : α → ℝ → ℝ≥0∞`, jointly measurable, vanishing
off `[c,d]`, finite almost everywhere, with `κ a = volume.withDensity (f a)` for every `a`. -/
theorem exists_jointDensity {α : Type*} [MeasurableSpace α] (κ : Kernel α ℝ) [IsMarkovKernel κ]
    (c d : ℝ) (hsupp : ∀ a, κ a (Icc c d)ᶜ = 0) (hac : ∀ a, κ a ≪ volume) :
    ∃ f : α → ℝ → ℝ≥0∞, Measurable (Function.uncurry f) ∧ (∀ a, ∀ x ∉ Icc c d, f a x = 0) ∧
      (∀ a, ∀ᵐ x, f a x < ∞) ∧ ∀ a, κ a = volume.withDensity (f a) := by
  set J : Set ℝ := Icc c d with hJ
  have hJm : MeasurableSet J := measurableSet_Icc
  let η : Kernel α ℝ := Kernel.const α (volume.restrict J)
  have : IsFiniteKernel η := by
    dsimp only [η]
    infer_instance
  have hκη : ∀ a, κ a ≪ η a := by
    intro a
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    have h1 : volume (A ∩ J) = 0 := by
      have := h0
      simpa [η, Measure.restrict_apply hA] using this
    have h2 : κ a (A ∩ J) = 0 := hac a h1
    refine le_antisymm ?_ bot_le
    calc κ a A ≤ κ a (A ∩ J) + κ a Jᶜ := by
          refine (measure_mono ?_).trans (measure_union_le _ _)
          intro x hx
          by_cases hxJ : x ∈ J
          · exact Or.inl ⟨hx, hxJ⟩
          · exact Or.inr hxJ
      _ = 0 := by rw [h2, hsupp a, add_zero]
  have hmeas : Measurable (Function.uncurry (κ.rnDeriv η)) := Kernel.measurable_rnDeriv κ η
  have hmeas' : Measurable (fun z : α × ℝ => J.indicator (κ.rnDeriv η z.1) z.2) := by
    have : (fun z : α × ℝ => J.indicator (κ.rnDeriv η z.1) z.2) =
        {z : α × ℝ | z.2 ∈ J}.indicator (Function.uncurry (κ.rnDeriv η)) := by
      funext z
      by_cases hz : z.2 ∈ J <;> simp [Set.indicator, hz, Function.uncurry]
    rw [this]
    exact hmeas.indicator (measurable_snd hJm)
  refine ⟨fun a x => J.indicator (κ.rnDeriv η a) x, hmeas', ?_, ?_, ?_⟩
  · intro a x hx
    simp [hx]
  · intro a
    have h1 : ∀ᵐ x ∂(volume.restrict J), κ.rnDeriv η a x < ∞ := Kernel.rnDeriv_lt_top κ η
    have h2 := (ae_restrict_iff' hJm).1 h1
    filter_upwards [h2] with x hx
    by_cases hxJ : x ∈ J
    · simp [hxJ, hx hxJ]
    · simp [hxJ]
  · intro a
    have h1 := Kernel.withDensity_rnDeriv_eq (κ := κ) (η := η) (a := a) (hκη a)
    rw [Kernel.withDensity_apply _ (Kernel.measurable_rnDeriv κ η)] at h1
    rw [← h1]
    simp only [η, Kernel.const_apply]
    rw [withDensity_indicator hJm]

end JointDensity

section Occupation

variable {E : Type*} [MeasureSpace E]

/-- **Occupation times.** Let `η` be a finite measure, `γ : Ω → ℝ → E` jointly measurable and
`N ⊆ E × ℝ` measurable. If for almost every `t ∈ [0, T]` the set of `ω` with `(γ ω t, t) ∈ N` is
`η`-null, then for `η`-almost every `ω` the set of times `t ∈ [0, T]` with `(γ ω t, t) ∈ N` is
Lebesgue-null (Tonelli on `η ⊗ dt`). -/
theorem ae_ae_notMem_of_null {Ω : Type*} [MeasurableSpace Ω] {η : Measure Ω} [IsFiniteMeasure η]
    {γ : Ω → ℝ → E} (hγ : Measurable (Function.uncurry γ)) {N : Set (E × ℝ)}
    (hN : MeasurableSet N) {T : ℝ}
    (h : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), η {ω | (γ ω t, t) ∈ N} = 0) :
    ∀ᵐ ω ∂η, volume {t ∈ Icc 0 T | (γ ω t, t) ∈ N} = 0 := by
  set A : Set (Ω × ℝ) := {p | (γ p.1 p.2, p.2) ∈ N} with hA
  have hAm : MeasurableSet A :=
    ((hγ.prodMk measurable_snd) hN)
  have hprod : (η.prod (volume.restrict (Icc 0 T))) A = 0 := by
    rw [Measure.prod_apply_symm hAm]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h] with t ht
    exact ht
  have := (Measure.measure_prod_null hAm).1 hprod
  filter_upwards [this] with ω hω
  have hsec : MeasurableSet (Prod.mk ω ⁻¹' A) := measurable_prodMk_left hAm
  rw [Measure.restrict_apply hsec] at hω
  have : Prod.mk ω ⁻¹' A ∩ Icc 0 T = {t ∈ Icc 0 T | (γ ω t, t) ∈ N} := by
    ext t; simp [hA, and_comm]
  rwa [this] at hω

/-- **Slices of a null set against a jointly measurable density.** If `m` is jointly measurable
and `N ⊆ E × ℝ` is measurable and Lebesgue-null, then for almost every `t ∈ [0, T]` the measure
`m (·, t) dx` gives no mass to the slice `{x | (x, t) ∈ N}` (Tonelli; this is where absolute
continuity of the marginals is used). -/
theorem ae_marginal_null [SigmaFinite (volume : Measure E)] {m : E → ℝ → ℝ}
    (hm : Measurable (Function.uncurry m)) {N : Set (E × ℝ)} (hN : MeasurableSet N)
    (hN0 : (volume : Measure E).prod volume N = 0) (T : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      (volume.withDensity fun x => ENNReal.ofReal (m x t)) {x | (x, t) ∈ N} = 0 := by
  set G : E × ℝ → ℝ≥0∞ := N.indicator (fun z => ENNReal.ofReal (m z.1 z.2)) with hG
  have hGm : Measurable G := (ENNReal.measurable_ofReal.comp hm).indicator hN
  have hnull : ((volume : Measure E).prod (volume.restrict (Icc 0 T))) N = 0 := by
    refine (Measure.measure_prod_null hN).2 ?_
    have h1 := (Measure.measure_prod_null hN).1 hN0
    filter_upwards [h1] with x hx
    refine nonpos_iff_eq_zero.1 ?_
    calc (volume.restrict (Icc 0 T)) (Prod.mk x ⁻¹' N)
        ≤ volume (Prod.mk x ⁻¹' N) := (Measure.le_iff'.1 Measure.restrict_le_self) _
      _ = 0 := hx
  have hint : ∫⁻ z, G z ∂((volume : Measure E).prod (volume.restrict (Icc 0 T))) = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with z hz
    simp [hG, Set.indicator_of_notMem hz]
  rw [lintegral_prod_symm' G hGm] at hint
  have hFm : Measurable fun t => ∫⁻ x, G (x, t) ∂(volume : Measure E) :=
    hGm.lintegral_prod_left'
  have := (lintegral_eq_zero_iff hFm).1 hint
  filter_upwards [this] with t ht
  have hNt : MeasurableSet {x | (x, t) ∈ N} := measurable_prodMk_right hN
  have e : ∫⁻ x, {x | (x, t) ∈ N}.indicator (fun a => ENNReal.ofReal (m a t)) x =
      ∫⁻ x, G (x, t) := by
    refine lintegral_congr fun x => ?_
    by_cases hx : (x, t) ∈ N <;> simp [hG, Set.indicator, hx]
  rw [withDensity_apply _ hNt, ← lintegral_indicator hNt, e]
  exact ht

/-- **Corollary.** Let `η` be a finite measure, `γ : Ω → ℝ → E` jointly measurable, and suppose
the time marginals `(γ · t)_# η` equal `m (·, t) dx` for `t ∈ [0, T]`, with `m` jointly
measurable. If `N ⊆ E × ℝ` is measurable and Lebesgue-null, then for `η`-almost every `ω` the
set of times `t ∈ [0, T]` with `(γ ω t, t) ∈ N` is Lebesgue-null. -/
theorem ae_ae_notMem_of_marginal [SigmaFinite (volume : Measure E)]
    {Ω : Type*} [MeasurableSpace Ω] {η : Measure Ω} [IsFiniteMeasure η]
    {γ : Ω → ℝ → E} (hγ : Measurable (Function.uncurry γ)) {m : E → ℝ → ℝ}
    (hm : Measurable (Function.uncurry m)) {T : ℝ}
    (hmarg : ∀ t ∈ Icc 0 T, η.map (fun ω => γ ω t) =
      volume.withDensity fun x => ENNReal.ofReal (m x t))
    {N : Set (E × ℝ)} (hN : MeasurableSet N) (hN0 : (volume : Measure E).prod volume N = 0) :
    ∀ᵐ ω ∂η, volume {t ∈ Icc 0 T | (γ ω t, t) ∈ N} = 0 := by
  refine ae_ae_notMem_of_null hγ hN ?_
  have h1 := ae_marginal_null hm hN hN0 T
  filter_upwards [h1, ae_restrict_mem measurableSet_Icc] with t ht htT
  have hNt : MeasurableSet {x | (x, t) ∈ N} := measurable_prodMk_right hN
  have hγt : Measurable fun ω => γ ω t := hγ.comp (measurable_id.prodMk measurable_const)
  have : {ω | (γ ω t, t) ∈ N} = (fun ω => γ ω t) ⁻¹' {x | (x, t) ∈ N} := rfl
  rw [this, ← Measure.map_apply hγt hNt, hmarg t htT]
  exact ht

end Occupation

end AnalysisBase.Transport

end
