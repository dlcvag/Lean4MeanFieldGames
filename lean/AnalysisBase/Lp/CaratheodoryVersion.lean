/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Measurable versions of Carathéodory functions

A function `f : X → S → β` is Carathéodory, in the measure-theoretic sense, when each section
`x ↦ f x s` is almost-everywhere measurable and `f x` is continuous for almost every `x`. Neither
condition makes `f` jointly measurable: changing `f` on a non-measurable subset of a null set of
`x` keeps both. This module proves the two facts that let such functions replace jointly
measurable ones in almost-everywhere statements:

1. `AnalysisBase.Lp.exists_measurable_ae_eq_of_caratheodory`: a Carathéodory function has a
   jointly measurable version, equal to it as a function of `s` for almost every `x`.
2. `AnalysisBase.Lp.aemeasurable_section_of_aemeasurable_prod`: conversely, a function that is
   almost-everywhere measurable for a product measure, and continuous on a set `K` in its second
   variable for almost every `x`, has almost-everywhere measurable sections at every point of `K`
   near which the second measure charges `K`.

Both are the standard arguments through a countable dense set of parameters; see Ekeland and
Temam, *Convex Analysis and Variational Problems*, Chapter VIII, §1.
-/

open MeasureTheory Filter Set Topology TopologicalSpace

namespace AnalysisBase.Lp

variable {X S β : Type*} [MeasurableSpace X]
  [TopologicalSpace β] [PseudoMetrizableSpace β] [MeasurableSpace β] [BorelSpace β]

/-- **Measurable version of a Carathéodory function.** Let `S` be a separable metrizable space
and `f : X → S → β`. If every section `x ↦ f x s` is `μ`-almost-everywhere measurable and `f x`
is continuous for `μ`-almost every `x`, there is a jointly measurable `g` with `g x = f x`, as
functions on `S`, for `μ`-almost every `x`. -/
theorem exists_measurable_ae_eq_of_caratheodory
    [TopologicalSpace S] [MetrizableSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [Zero β]
    {μ : Measure X} {f : X → S → β}
    (hmeas : ∀ s, AEMeasurable (fun x => f x s) μ)
    (hcont : ∀ᵐ x ∂μ, Continuous (f x)) :
    ∃ g : X → S → β, Measurable (Function.uncurry g) ∧ ∀ᵐ x ∂μ, g x = f x := by
  classical
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense S
  set N₀ : Set X := {x | ¬ Continuous (f x)} ∪
    ⋃ s ∈ D, {x | ¬ (f x s = (hmeas s).mk _ x)} with hN₀_def
  have hN₀ : μ N₀ = 0 := by
    refine measure_union_null (ae_iff.1 hcont) ?_
    exact (measure_biUnion_null_iff hDc).2 fun s _ => ae_iff.1 (hmeas s).ae_eq_mk
  set N : Set X := toMeasurable μ N₀ with hN_def
  have hNm : MeasurableSet N := measurableSet_toMeasurable μ N₀
  have hsub : N₀ ⊆ N := subset_toMeasurable μ N₀
  have hN : μ N = 0 := by rw [hN_def, measure_toMeasurable]; exact hN₀
  have hoff : ∀ x, x ∉ N → Continuous (f x) ∧ ∀ s ∈ D, f x s = (hmeas s).mk _ x := by
    intro x hx
    have hx₀ : x ∉ N₀ := fun h => hx (hsub h)
    simp only [hN₀_def, mem_union, mem_ofPred_eq, mem_iUnion, not_or, not_exists,
      not_not] at hx₀
    exact ⟨hx₀.1, fun s hs => hx₀.2 s hs⟩
  set g : X → S → β := fun x s => if x ∈ N then 0 else f x s with hg_def
  refine ⟨g, ?_, ?_⟩
  · have hsec : ∀ s, Measurable (fun x => g x s) := by
      intro s
      have hs : s ∈ closure D := by rw [hDd.closure_eq]; exact mem_univ s
      obtain ⟨t, htD, hts⟩ := mem_closure_iff_seq_limit.1 hs
      refine measurable_of_tendsto_metrizable (f := fun n x => g x (t n)) (fun n => ?_) ?_
      · have heq : (fun x => g x (t n)) = N.piecewise (fun _ => 0) ((hmeas (t n)).mk _) := by
          funext x
          by_cases hx : x ∈ N
          · simp [hg_def, hx]
          · simp [hg_def, hx, (hoff x hx).2 (t n) (htD n)]
        rw [heq]
        exact Measurable.piecewise hNm measurable_const (hmeas (t n)).measurable_mk
      · rw [tendsto_pi_nhds]
        intro x
        by_cases hx : x ∈ N
        · simp only [hg_def, hx, ite_true]
          exact tendsto_const_nhds
        · simp only [hg_def, hx, ite_false]
          exact ((hoff x hx).1.tendsto s).comp hts
    have hcg : ∀ x, Continuous (g x) := by
      intro x
      by_cases hx : x ∈ N
      · simp only [hg_def, hx, ite_true]
        exact continuous_const
      · simp only [hg_def, hx, ite_false]
        exact (hoff x hx).1
    have hu : Measurable (Function.uncurry fun s x => g x s) :=
      measurable_uncurry_of_continuous_of_measurable (u := fun s x => g x s) hcg hsec
    exact hu.comp measurable_swap
  · filter_upwards [compl_mem_ae_iff.2 hN] with x hx
    funext s
    simp [hg_def, show x ∉ N from hx]

/-- **Sections of a function measurable for a product measure.** Let `f : X → S → β` be
almost-everywhere measurable for `μ.prod ν`, and continuous on `K ⊆ S` in its second variable for
`μ`-almost every `x`. If `ν` charges `U ∩ K` for every neighbourhood `U` of a point `s ∈ K`, then
`x ↦ f x s` is `μ`-almost-everywhere measurable. -/
theorem aemeasurable_section_of_aemeasurable_prod
    [TopologicalSpace S] [FrechetUrysohnSpace S] [MeasurableSpace S]
    {μ : Measure X} {ν : Measure S} [SFinite μ] [SFinite ν] {K : Set S} {f : X → S → β}
    (hf : AEMeasurable (Function.uncurry f) (μ.prod ν))
    (hcont : ∀ᵐ x ∂μ, ContinuousOn (f x) K)
    {s : S} (hs : s ∈ K) (hK : ∀ U ∈ 𝓝 s, ν (U ∩ K) ≠ 0) :
    AEMeasurable (fun x => f x s) μ := by
  classical
  set F := hf.mk _ with hF_def
  have hF : Measurable F := hf.measurable_mk
  set E := toMeasurable (μ.prod ν) {z | ¬ (Function.uncurry f z = F z)} with hE_def
  have hE : MeasurableSet E := measurableSet_toMeasurable _ _
  have hE0 : (μ.prod ν) E = 0 := by
    rw [hE_def, measure_toMeasurable]; exact ae_iff.1 hf.ae_eq_mk
  have h1 : ∀ᵐ x ∂μ, ∀ᵐ t ∂ν, (x, t) ∉ E :=
    Measure.ae_ae_of_ae_prod (p := fun z => z ∉ E) (compl_mem_ae_iff.2 hE0)
  have h2 : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, (x, t) ∉ E :=
    (Measure.ae_ae_comm (p := fun x t => (x, t) ∉ E) hE.compl).1 h1
  set G : Set S := {t | ∀ᵐ x ∂μ, (x, t) ∉ E} with hG_def
  have hG : ν Gᶜ = 0 := ae_iff.1 h2
  have hcl : s ∈ closure (G ∩ K) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    by_contra hne
    apply hK U hU
    refine measure_mono_null (s := U ∩ K) (t := Gᶜ)
      (fun t (ht : t ∈ U ∩ K) (htG : t ∈ G) => hne ⟨t, ht.1, htG, ht.2⟩) hG
  obtain ⟨t, htGK, hts⟩ := mem_closure_iff_seq_limit.1 hcl
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun n x => f x (t n)) (fun n => ?_) ?_
  · refine ⟨fun x => F (x, t n), hF.comp measurable_prodMk_right, ?_⟩
    filter_upwards [(htGK n).1] with x hx
    by_contra hne
    exact hx (subset_toMeasurable _ _ hne)
  · filter_upwards [hcont] with x hx
    exact (hx s hs).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hts, Eventually.of_forall fun n => (htGK n).2⟩)

end AnalysisBase.Lp
