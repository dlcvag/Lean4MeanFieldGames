/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The Banach space `C¹` on a compact set

For a compact set `K` in a normed space `E`, the space of pairs `(v, d)` with `v : C(K, ℝ)`,
`d : C(K, E →L[ℝ] ℝ)` and `d x` the Fréchet derivative of `v` at every interior point `x` of `K`,
with the sup norm on both components. For a set with dense interior (a closed box, a closed ball)
`d` is determined by `v` through continuity, and the pair is `v ∈ C¹(K)` with its derivative
extended to the boundary; in general `d` is part of the datum.

The point of the construction is completeness: a uniform limit of such pairs is such a pair, by the
theorem on uniform limits of derivatives. This is what the Fenchel–Rockafellar theorem needs of the
primal space `C¹(Q̄_T)` of Gomes–Ricciardi (paper 1132, 1158).

## Main definitions and results

* `AnalysisBase.FunctionalAnalysis.extendByZero`: a function on `K` as a function on `E`.
* `AnalysisBase.FunctionalAnalysis.IsC1Pair`: the condition on `(v, d)`.
* `AnalysisBase.FunctionalAnalysis.C1Space`: the closed subspace of pairs.
* `AnalysisBase.FunctionalAnalysis.isClosed_isC1Pair`, `instance : CompleteSpace (C1Space K)`.
-/

open Filter Topology Set
open scoped Classical

namespace AnalysisBase.FunctionalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function on a subset `K` of `E` as a function on `E` (zero off `K`). -/
noncomputable def extendByZero (K : Set E) (v : K → ℝ) : E → ℝ :=
  fun y => if h : y ∈ K then v ⟨y, h⟩ else 0

theorem extendByZero_of_mem (K : Set E) (v : K → ℝ) {y : E} (hy : y ∈ K) :
    extendByZero K v y = v ⟨y, hy⟩ := by
  simp [extendByZero, hy]

/-- The derivative extended by zero off `K`. -/
noncomputable def extendDeriv (K : Set E) (d : K → E →L[ℝ] ℝ) : E → E →L[ℝ] ℝ :=
  fun y => if h : y ∈ K then d ⟨y, h⟩ else 0

section

variable (K : Set E) [CompactSpace K]

/-- `(v, d)` is a `C¹` pair on `K`: `d` is the Fréchet derivative of `v` at interior points. -/
def IsC1Pair (p : C(K, ℝ) × C(K, E →L[ℝ] ℝ)) : Prop :=
  ∀ y ∈ interior K, HasFDerivAt (extendByZero K p.1) (extendDeriv K p.2 y) y

/-- The set of `C¹` pairs is closed in the product of the sup-norm spaces: a uniform limit of
derivatives is the derivative of the uniform limit. -/
theorem isClosed_isC1Pair : IsClosed {p : C(K, ℝ) × C(K, E →L[ℝ] ℝ) | IsC1Pair K p} := by
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hp
  intro y hy
  have hyK : y ∈ K := interior_subset hy
  have hU : IsOpen (interior K) := isOpen_interior
  -- coordinatewise convergence
  have h1 : Tendsto (fun n => (u n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have h2 : Tendsto (fun n => (u n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  refine hasFDerivAt_of_tendstoUniformlyOn (l := atTop) (f := fun n => extendByZero K (u n).1)
    (f' := fun n z => extendDeriv K (u n).2 z) (g' := fun z => extendDeriv K p.2 z) hU ?_ ?_ ?_ hy
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have := (Metric.tendsto_nhds.mp h2) ε hε
    filter_upwards [this] with n hn z hz
    have hzK : z ∈ K := interior_subset hz
    simp only [extendDeriv, hzK, dite_true]
    rw [dist_comm]
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist _) hn
  · intro n z hz
    exact hu n z hz
  · intro z hz
    have hzK : z ∈ K := interior_subset hz
    simp only [extendByZero_of_mem K _ hzK]
    exact ((ContinuousMap.evalCLM ℝ (⟨z, hzK⟩ : K)).continuous.tendsto p.1).comp h1

/-- The space of `C¹` pairs on a compact set. -/
def C1Space : Submodule ℝ (C(K, ℝ) × C(K, E →L[ℝ] ℝ)) where
  carrier := {p | IsC1Pair K p}
  add_mem' := by
    intro p q hp hq y hy
    have := (hp y hy).add (hq y hy)
    convert this using 1
    · funext z
      by_cases hz : z ∈ K <;> simp [extendByZero, hz]
    · by_cases hz : y ∈ K <;> simp [extendDeriv, hz]
  zero_mem' := by
    intro y hy
    have : extendByZero K (0 : C(K, ℝ)) = 0 := by
      funext z; by_cases hz : z ∈ K <;> simp [extendByZero, hz]
    have h2 : extendDeriv K (0 : C(K, E →L[ℝ] ℝ)) y = 0 := by
      by_cases hz : y ∈ K <;> simp [extendDeriv, hz]
    simp only [Prod.fst_zero, Prod.snd_zero, this, h2]
    exact hasFDerivAt_const (0 : ℝ) y
  smul_mem' := by
    intro c p hp y hy
    have := (hp y hy).const_smul c
    convert this using 1
    · funext z
      by_cases hz : z ∈ K <;> simp [extendByZero, hz]
    · by_cases hz : y ∈ K <;> simp [extendDeriv, hz]

instance : CompleteSpace (C1Space K) :=
  (isClosed_isC1Pair K).completeSpace_coe

end

end AnalysisBase.FunctionalAnalysis
