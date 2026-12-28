/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.ProjectiveLimitCountable

/-!
# Brownian motion at countably many times

Øksendal, *Stochastic Differential Equations*, Section 2.2, builds Brownian motion with
Kolmogorov's extension theorem (Theorem 2.1.5) over all times `t ≥ 0`. That theorem is not at the
pinned versions of Mathlib and TauCeti for an uncountable set of times, but TauCeti has it for a
countable one. This file restricts Mathlib's finite-dimensional laws of real Brownian motion,
`ProbabilityTheory.BrownianReal.projectiveFamily`, to the finite sets of times of a set `S`, and
for a countable `S` realizes them on the product space `S → ℝ`.

## Main definitions

* `AnalysisBase.Stochastic.brownianFamilyOn S`: the finite-dimensional laws of real Brownian
  motion at the times of `S`, indexed by the finite sets of points of `S`.
* `AnalysisBase.Stochastic.IsPreBrownianOn S Y P`: the finite-dimensional laws of `Y` at the
  times of `S` are those of real Brownian motion started at `0`.
* `AnalysisBase.Stochastic.coordProcessOn S`: the coordinate process on `S → ℝ`, extended by `0`
  at the times outside `S`.
* `AnalysisBase.Stochastic.dyadicTimes`: the dyadic times `k / 2 ^ n`.

## Main statements

* `AnalysisBase.Stochastic.isProjectiveMeasureFamily_brownianFamilyOn`: the family is projective.
* `AnalysisBase.Stochastic.exists_isProjectiveLimit_brownianFamilyOn`: for a countable `S` it has
  a projective limit, a probability measure on `S → ℝ` (TauCeti's Kolmogorov extension theorem).
* `AnalysisBase.Stochastic.isPreBrownianOn_coordProcessOn`: under that limit the coordinate process
  is a pre-Brownian motion at the times of `S`.
* `AnalysisBase.Stochastic.IsPreBrownianOn.isProjectiveLimit_map`: the law at the times of a
  subset `D` of `S` of a pre-Brownian motion at the times of `S` is the projective limit for `D`;
  with Mathlib's `IsProjectiveLimit.unique`, it does not depend on the process.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

section Family

variable (S : Set ℝ≥0)

/-- Relabel a function on the times of `J` (a finite set of points of `S`) by the points of `J`. -/
def relabelOn (J : Finset S) :
    ((J.map (Function.Embedding.subtype (· ∈ S))) → ℝ) → (J → ℝ) :=
  fun y j ↦ y ⟨j.1.1, Finset.mem_map_of_mem _ j.2⟩

lemma measurable_relabelOn (J : Finset S) : Measurable (relabelOn S J) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- The finite-dimensional laws of real Brownian motion started at `0` at the times of a set `S`,
indexed by the finite sets `J` of points of `S`: the law over `J` is Mathlib's
`BrownianReal.projectiveFamily` over the times of `J`, the centred Gaussian law with covariance
`min s t`, with its coordinates relabelled by the points of `J`. -/
noncomputable def brownianFamilyOn (J : Finset S) : Measure (J → ℝ) :=
  (BrownianReal.projectiveFamily (J.map (Function.Embedding.subtype (· ∈ S)))).map
    (relabelOn S J)

instance (J : Finset S) : IsProbabilityMeasure (brownianFamilyOn S J) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_relabelOn S J).aemeasurable).mpr
    inferInstance

/-- The finite-dimensional laws of Brownian motion at the times of `S` form a projective family. -/
theorem isProjectiveMeasureFamily_brownianFamilyOn :
    IsProjectiveMeasureFamily (α := fun _ : S ↦ ℝ) (brownianFamilyOn S) := by
  intro I J hJI
  have hmap : J.map (Function.Embedding.subtype (· ∈ S)) ⊆
      I.map (Function.Embedding.subtype (· ∈ S)) := Finset.map_subset_map.mpr hJI
  simp only [brownianFamilyOn]
  rw [BrownianReal.isProjectiveMeasureFamily_projectiveFamily _ _ hmap,
    Measure.map_map (measurable_relabelOn S J) (Finset.measurable_restrict₂ hmap),
    Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : S ↦ ℝ) hJI)
      (measurable_relabelOn S I)]
  rfl

/-- **Kolmogorov's extension theorem for Brownian motion at countably many times.** For a
countable set of times `S`, the finite-dimensional laws of Brownian motion at the times of `S` are
the marginals of a probability measure on `S → ℝ`. -/
theorem exists_isProjectiveLimit_brownianFamilyOn {S : Set ℝ≥0} (hS : S.Countable) :
    ∃ μ : Measure (S → ℝ), IsProbabilityMeasure μ ∧ IsProjectiveLimit μ (brownianFamilyOn S) := by
  have := hS.to_subtype
  exact Upstream.exists_isProjectiveLimit_of_countable (X := fun _ : S ↦ ℝ) _
    (isProjectiveMeasureFamily_brownianFamilyOn S)

end Family

/-- A real process `Y` is a **pre-Brownian motion at the times of `S`** under `P` when, for every
finite set `I` of times in `S`, the law of `(Y t)_{t ∈ I}` is that of real Brownian motion started
at `0`, Mathlib's `BrownianReal.projectiveFamily I`. With `S = univ` this is Mathlib's
`IsPreBrownianReal`. -/
def IsPreBrownianOn {Ω : Type*} [MeasurableSpace Ω] (S : Set ℝ≥0) (Y : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) : Prop :=
  ∀ I : Finset ℝ≥0, (↑I : Set ℝ≥0) ⊆ S →
    HasLaw (fun ω ↦ I.restrict (Y · ω)) (BrownianReal.projectiveFamily I) P

/-- The coordinate process at the times of `S` on `S → ℝ`, extended by `0` at the other times. -/
noncomputable def coordProcessOn (S : Set ℝ≥0) (t : ℝ≥0) (ω : S → ℝ) : ℝ :=
  open Classical in if h : t ∈ S then ω ⟨t, h⟩ else 0

lemma coordProcessOn_of_mem {S : Set ℝ≥0} {t : ℝ≥0} (h : t ∈ S) (ω : S → ℝ) :
    coordProcessOn S t ω = ω ⟨t, h⟩ := by
  simp [coordProcessOn, h]

lemma measurable_coordProcessOn (S : Set ℝ≥0) (t : ℝ≥0) : Measurable (coordProcessOn S t) := by
  unfold coordProcessOn
  split_ifs with h
  · exact measurable_pi_apply _
  · exact measurable_const

/-- Relabelling the law of Brownian motion over a finite set of times along an equality of finite
sets changes nothing. -/
private lemma projectiveFamily_map_of_eq {I I' : Finset ℝ≥0} (h : I' = I)
    (f : (I' → ℝ) → (I → ℝ)) (hf : ∀ y (i : I) (i' : I'), (i' : ℝ≥0) = i → f y i = y i') :
    (BrownianReal.projectiveFamily I').map f = BrownianReal.projectiveFamily I := by
  subst h
  have : f = id := funext fun y ↦ funext fun i ↦ hf y i i rfl
  rw [this, Measure.map_id]

/-- Under a projective limit of the laws of Brownian motion at the times of `S`, the coordinate
process is a pre-Brownian motion at the times of `S`. -/
theorem isPreBrownianOn_coordProcessOn {S : Set ℝ≥0} {μ : Measure (S → ℝ)}
    (hμ : IsProjectiveLimit μ (brownianFamilyOn S)) :
    IsPreBrownianOn S (coordProcessOn S) μ := by
  classical
  intro I hIS
  have hmeas : Measurable fun ω ↦ I.restrict (coordProcessOn S · ω) :=
    Measurable.of_eval fun i ↦ measurable_coordProcessOn S i
  refine ⟨hmeas.aemeasurable, ?_⟩
  let J : Finset S := I.subtype (· ∈ S)
  have hJ : J.map (Function.Embedding.subtype (· ∈ S)) = I :=
    Finset.subtype_map_of_mem fun x hx ↦ hIS hx
  let r : (J → ℝ) → (I → ℝ) := fun z i ↦ z ⟨⟨i.1, hIS i.2⟩, Finset.mem_subtype.mpr i.2⟩
  have hr : Measurable r := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hcomp : (fun ω ↦ I.restrict (coordProcessOn S · ω)) = r ∘ J.restrict := by
    funext ω i
    simp [r, Finset.restrict, coordProcessOn_of_mem (hIS i.2)]
  rw [hcomp, ← Measure.map_map hr (Finset.measurable_restrict J), hμ J, brownianFamilyOn,
    Measure.map_map hr (measurable_relabelOn S J)]
  refine projectiveFamily_map_of_eq hJ _ fun y i i' hi ↦ ?_
  simp only [Function.comp_apply, relabelOn, r]
  congr 1
  exact Subtype.ext hi.symm

/-- The law at the times of a subset `D` of `S` of a pre-Brownian motion at the times of `S` is a
projective limit of the laws of Brownian motion at the times of `D`. By Mathlib's
`IsProjectiveLimit.unique` it is therefore the same for all such processes. -/
theorem IsPreBrownianOn.isProjectiveLimit_map {Ω : Type*} [MeasurableSpace Ω] {S D : Set ℝ≥0}
    (hDS : D ⊆ S) {Y : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hY : IsPreBrownianOn S Y P)
    (hYm : ∀ t, Measurable (Y t)) :
    IsProjectiveLimit (P.map fun ω (q : D) ↦ Y q ω) (brownianFamilyOn D) := by
  intro J
  have hYD : Measurable fun ω (q : D) ↦ Y q ω := Measurable.of_eval fun q ↦ hYm q
  have hYJ : Measurable fun ω ↦ (J.map (Function.Embedding.subtype (· ∈ D))).restrict (Y · ω) :=
    Measurable.of_eval fun i ↦ hYm i
  have hJS : (↑(J.map (Function.Embedding.subtype (· ∈ D))) : Set ℝ≥0) ⊆ S := by
    intro t ht
    obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp ht
    exact hDS q.2
  rw [Measure.map_map (Finset.measurable_restrict J) hYD, brownianFamilyOn,
    ← (hY _ hJS).map_eq, Measure.map_map (measurable_relabelOn D J) hYJ]
  rfl

/-- The dyadic times `k / 2 ^ n`, for `k, n ∈ ℕ`. -/
noncomputable def dyadicTimes : Set ℝ≥0 := Set.range fun p : ℕ × ℕ ↦ (p.1 : ℝ≥0) / 2 ^ p.2

lemma countable_dyadicTimes : dyadicTimes.Countable := Set.countable_range _

lemma natCast_div_pow_mem_dyadicTimes (k n : ℕ) : (k : ℝ≥0) / 2 ^ n ∈ dyadicTimes :=
  ⟨(k, n), rfl⟩

end AnalysisBase.Stochastic
