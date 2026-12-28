/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-! # Laws of processes on two probability spaces

Groundwork for Øksendal, *Stochastic Differential Equations*, Lemma 5.3.1 (weak uniqueness of
solutions of stochastic differential equations), whose proof compares processes built on two
different probability spaces.

A process `Γ : Ω → (ι → E)`, seen as a random element of the product space with the product
σ-algebra, has the same law on two spaces as soon as its finite-dimensional laws agree: both laws
are projective limits of the same family of finite-dimensional laws, and such a limit is unique
(`MeasureTheory.IsProjectiveLimit.unique`). Then every measurable function of the process has the
same law on both spaces, whatever finitely many times it reads, with no bookkeeping of those times.

Limits in probability are taken one coordinate at a time: convergence in probability of each
coordinate of a finite family gives convergence in probability of the vector, for the supremum
distance of the product, and two sequences that converge give a convergent sequence of pairs.

## Main results

* `AnalysisBase.Stochastic.map_eq_map_of_forall_finset`: equal finite-dimensional laws give equal
  laws on the product space.
* `AnalysisBase.Stochastic.tendstoInMeasure_pi`: coordinatewise convergence in probability of a
  finite family gives convergence in probability of the vector.
* `AnalysisBase.Stochastic.tendstoInMeasure_prodMk`: convergence in probability of two sequences
  gives convergence in probability of the pairs.
* `AnalysisBase.Stochastic.tendstoInMeasure_const_self`: a constant sequence converges in
  probability to its value.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnalysisBase.Stochastic

/-- **Equal finite-dimensional laws give equal laws** of a process: if `Γ` under `P` and `Γ'` under
`P'`, two measurable maps into a product space `∀ i, E i`, have the same joint law at every finite
set `I` of indices, then they have the same law on the product space. -/
theorem map_eq_map_of_forall_finset {Ω Ω' ι : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P]
    {Γ : Ω → ∀ i, E i} {Γ' : Ω' → ∀ i, E i} (hΓ : Measurable Γ) (hΓ' : Measurable Γ')
    (h : ∀ I : Finset ι, P.map (fun ω (i : I) ↦ Γ ω i) = P'.map (fun ω (i : I) ↦ Γ' ω i)) :
    P.map Γ = P'.map Γ' := by
  refine IsProjectiveLimit.unique (P := fun I ↦ P.map (fun ω (i : I) ↦ Γ ω i)) ?_ ?_
  · intro I
    rw [Measure.map_map (Finset.measurable_restrict I) hΓ]
    rfl
  · intro I
    rw [Measure.map_map (Finset.measurable_restrict I) hΓ']
    exact (h I).symm

/-- **Coordinatewise convergence in probability gives convergence of the vector**: if each
coordinate `f n · i` of a finite family converges in probability to `g · i`, then `f n → g` in
probability for the supremum distance of `∀ i, E i`. -/
theorem tendstoInMeasure_pi {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {E : ι → Type*} [∀ i, PseudoEMetricSpace (E i)] {f : ℕ → Ω → ∀ i, E i}
    {g : Ω → ∀ i, E i} (h : ∀ i, TendstoInMeasure μ (fun n ω ↦ f n ω i) atTop fun ω ↦ g ω i) :
    TendstoInMeasure μ f atTop g := by
  intro ε hε
  have hsub : ∀ n, {ω | ε ≤ edist (f n ω) (g ω)} ⊆ ⋃ i, {ω | ε ≤ edist (f n ω i) (g ω i)} := by
    intro n ω hω
    rw [Set.mem_ofPred_eq, edist_pi_def, Finset.le_sup_iff (by simpa using hε)] at hω
    obtain ⟨i, -, hi⟩ := hω
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  have hsum : Tendsto (fun n ↦ ∑ i, μ {ω | ε ≤ edist (f n ω i) (g ω i)}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦ h i ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n ↦ zero_le)
    fun n ↦ (measure_mono (hsub n)).trans (measure_iUnion_fintype_le _ _)

/-- **Convergence in probability of pairs**: if `f n → g` and `f' n → g'` in probability, then
`(f n, f' n) → (g, g')` in probability for the maximum distance of the product. -/
theorem tendstoInMeasure_prodMk {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [PseudoEMetricSpace E] [PseudoEMetricSpace F] {f : ℕ → Ω → E} {g : Ω → E}
    {f' : ℕ → Ω → F} {g' : Ω → F} (h : TendstoInMeasure μ f atTop g)
    (h' : TendstoInMeasure μ f' atTop g') :
    TendstoInMeasure μ (fun n ω ↦ (f n ω, f' n ω)) atTop fun ω ↦ (g ω, g' ω) := by
  intro ε hε
  have hsub : ∀ n, {ω | ε ≤ edist (f n ω, f' n ω) (g ω, g' ω)} ⊆
      {ω | ε ≤ edist (f n ω) (g ω)} ∪ {ω | ε ≤ edist (f' n ω) (g' ω)} := by
    intro n ω hω
    rw [Set.mem_ofPred_eq, Prod.edist_eq, le_max_iff] at hω
    exact hω
  have hsum : Tendsto (fun n ↦ μ {ω | ε ≤ edist (f n ω) (g ω)} +
      μ {ω | ε ≤ edist (f' n ω) (g' ω)}) atTop (𝓝 0) := by
    simpa using (h ε hε).add (h' ε hε)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n ↦ zero_le)
    fun n ↦ (measure_mono (hsub n)).trans (measure_union_le _ _)

/-- **A constant sequence converges in probability to its value.** -/
theorem tendstoInMeasure_const_self {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [PseudoEMetricSpace E] (g : Ω → E) :
    TendstoInMeasure μ (fun (_ : ℕ) ↦ g) atTop g := by
  intro ε hε
  simp [hε.ne']

end AnalysisBase.Stochastic
