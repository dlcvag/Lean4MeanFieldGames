/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Versions of adapted processes when the filtration contains the null sets

Øksendal, *Stochastic Differential Equations*, Definition 3.1.2, adds the sets of measure zero to
the filtration. Then a version of an `ℱ_t`-measurable random variable is `ℱ_t`-measurable, so any
measurable version of a process with `ℱ_t`-measurable versions is adapted, and is a martingale as
soon as its conditional expectations behave as those of a martingale. This is how a version of
the Itô integral, such as its continuous version, is a martingale (Øksendal, Corollary 3.2.6).

## Main results

* `AnalysisBase.Stochastic.stronglyMeasurable_of_aestronglyMeasurable_of_null`: if `m` contains the
  `P`-null measurable sets, a measurable real function with an `m`-measurable version is
  `m`-measurable.
* `AnalysisBase.Stochastic.martingale_of_condExp_ae_eq_of_null`: a measurable real process whose
  values have `ℱ_t`-measurable versions and satisfy `E[M_t | ℱ_s] = M_s` is a martingale, when
  `ℱ_0` contains the null sets.
-/

open MeasureTheory

namespace AnalysisBase.Stochastic

/-- If the σ-algebra `m` contains every `P`-null measurable set, a measurable real function with an
`m`-measurable version is `m`-measurable: it differs from that version on an `m`-measurable null
set, and on it every subset that is measurable is null too. -/
theorem stronglyMeasurable_of_aestronglyMeasurable_of_null {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (hm : m ≤ mΩ) (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[m] s)
    {X : Ω → ℝ} (hX : Measurable X) (hXm : AEStronglyMeasurable[m] X P) :
    StronglyMeasurable[m] X := by
  obtain ⟨Y, hYm, hXY⟩ := hXm
  have hY : Measurable[m] Y := hYm.measurable
  have hNmeas : MeasurableSet {ω | X ω ≠ Y ω} := (measurableSet_eq_fun hX (hY.mono hm le_rfl)).compl
  have hN0 : P {ω | X ω ≠ Y ω} = 0 := ae_iff.1 hXY
  refine Measurable.stronglyMeasurable fun A hA ↦ ?_
  have h1 : MeasurableSet[m] ({ω | X ω ≠ Y ω} ∩ X ⁻¹' A) :=
    hnull _ (hNmeas.inter (hX hA)) (measure_mono_null Set.inter_subset_left hN0)
  have h2 : MeasurableSet[m] ({ω | X ω ≠ Y ω}ᶜ ∩ Y ⁻¹' A) :=
    (hnull _ hNmeas hN0).compl.inter (hY hA)
  convert h1.union h2 using 1
  ext ω
  by_cases hω : X ω = Y ω
  · simp [hω]
  · simp [hω]

/-- **A version of a martingale is a martingale** when the filtration contains the null sets: a
process `M` of measurable real random variables, each with an `ℱ_t`-measurable version, with
`E[M_t | ℱ_s] = M_s` almost surely for `s ≤ t`, is a martingale for `ℱ`, if `ℱ_0` contains the
`P`-null measurable sets (Øksendal, Definition 3.1.2). -/
theorem martingale_of_condExp_ae_eq_of_null {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Preorder ι]
    [OrderBot ι] {ℱ : MeasureTheory.Filtration ι mΩ} {P : Measure Ω}
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ ⊥] s) {M : ι → Ω → ℝ}
    (hMm : ∀ t, Measurable (M t)) (hMa : ∀ t, AEStronglyMeasurable[ℱ t] (M t) P)
    (hM : ∀ s t, s ≤ t → P[M t | ℱ s] =ᵐ[P] M s) : Martingale M ℱ P :=
  ⟨fun t ↦ stronglyMeasurable_of_aestronglyMeasurable_of_null (ℱ.le t)
    (fun s hs hs0 ↦ ℱ.mono bot_le _ (hnull s hs hs0)) (hMm t) (hMa t), hM⟩

end AnalysisBase.Stochastic
