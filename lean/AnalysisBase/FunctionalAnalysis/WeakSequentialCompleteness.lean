/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.ReflexiveGeneral

/-!
# Reflexive spaces are weakly sequentially complete

A. Friedman, *Foundations of Modern Analysis* (1982), Theorem 4.10.9, printed p. 163: a reflexive
normed linear space is weakly sequentially complete, that is, every weak Cauchy sequence converges
weakly. Neither Mathlib nor TauCeti has it, and the library had only the Hilbert case, as a private
lemma of `AnalysisBase.FunctionalAnalysis.SeparableHilbert`.

* `AnalysisBase.FunctionalAnalysis.isBounded_range_of_weakly_cauchy`: a weak Cauchy sequence in a
  normed space is norm bounded (Banach–Steinhaus in the dual).
* `AnalysisBase.FunctionalAnalysis.exists_weakly_tendsto_of_weakly_cauchy_of_reflexive`
  (**Theorem 4.10.9**): if the canonical embedding of `E` into its bidual is onto and `f (x n)` is
  Cauchy for every `f ∈ E*`, then there is `y` with `f (x n) → f y` for every `f ∈ E*`.

The proof follows the book: the sequence is bounded, hence, by reflexivity, has a weakly convergent
subsequence, and the weak limit of the subsequence is the weak limit of the whole sequence because
`f (x n)` converges for each `f`. Reflexivity is expressed, as everywhere in the library, as
surjectivity of `NormedSpace.inclusionInDoubleDual ℝ E`. As in the library, the scalar field is `ℝ`;
the book allows `ℂ` too.
-/

namespace AnalysisBase.FunctionalAnalysis

open Filter Topology

/-- A weak Cauchy sequence in a real normed space is bounded in norm. (This is the Banach–Steinhaus
theorem applied to the evaluation functionals on the Banach space `E*`.) -/
theorem isBounded_range_of_weakly_cauchy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → E} (hx : ∀ f : StrongDual ℝ E, CauchySeq (fun n => f (x n))) :
    Bornology.IsBounded (Set.range x) := by
  let J := NormedSpace.inclusionInDoubleDual ℝ E
  have h : ∀ f : StrongDual ℝ E, ∃ C : ℝ, ∀ n, ‖J (x n) f‖ ≤ C := by
    intro f
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hx f).isBounded_range
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun n => J (x n)) h
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h_norm : ‖J (x n)‖ = ‖x n‖ :=
    (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := E)).norm_map (x n)
  rw [← h_norm]
  exact hC n

/-- **Weak sequential completeness of reflexive spaces** (Friedman, Theorem 4.10.9). A reflexive
real normed space is weakly sequentially complete: every weak Cauchy sequence converges weakly.
Reflexivity means that the canonical embedding `NormedSpace.inclusionInDoubleDual ℝ E` into the
bidual is surjective. -/
theorem exists_weakly_tendsto_of_weakly_cauchy_of_reflexive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {x : ℕ → E} (hx : ∀ f : StrongDual ℝ E, CauchySeq (fun n => f (x n))) :
    ∃ y : E, ∀ f : StrongDual ℝ E, Tendsto (fun n => f (x n)) atTop (𝓝 (f y)) := by
  obtain ⟨y, φ, hφ, hy⟩ :=
    exists_subseq_weakly_tendsto_of_reflexive hE (isBounded_range_of_weakly_cauchy hx)
  refine ⟨y, fun f => ?_⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hx f)
  have hsub : Tendsto (fun n => f (x (φ n))) atTop (𝓝 L) := hL.comp hφ.tendsto_atTop
  have : L = f y := tendsto_nhds_unique hsub (hy f)
  rwa [← this]

end AnalysisBase.FunctionalAnalysis
