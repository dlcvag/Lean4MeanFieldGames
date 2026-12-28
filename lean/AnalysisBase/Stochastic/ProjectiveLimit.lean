/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.ProjectiveLimitCountable

/-!
# Kolmogorov's extension theorem for projective families

Over any index type, a projective family of probability measures on the finite subproducts of a
family of standard Borel spaces is the family of finite-dimensional marginals of a probability
measure on the whole product. This is Kolmogorov's extension theorem (Øksendal, *Stochastic
Differential Equations*, Theorem 2.1.5), in the language of projective families. The book's
form, for families of laws indexed by tuples of times, is in
`AnalysisBase.Stochastic.KolmogorovExtension`.

The proof adapts Mathlib's construction of the product of arbitrarily many probability measures,
`MeasureTheory.Measure.infinitePi`, and its key lemma `MeasureTheory.piContent_tendsto_zero`
(`Mathlib/Probability/ProductMeasure.lean`), with Mathlib's `projectiveFamilyContent` of the family
in place of the product content. The content of a decreasing sequence of measurable cylinders with
empty intersection tends to `0`, so the content is σ-subadditive and Carathéodory's theorem extends
it to a measure. A sequence of cylinders depends only on a countable set `u` of coordinates, and on
the product indexed by `u` the content is given by a true measure: the projective limit of the
family restricted to `u`, which exists by Kolmogorov's theorem on countable index types
(`AnalysisBase.Stochastic.Upstream.exists_isProjectiveLimit_of_countable`).

## Main results

* `AnalysisBase.Stochastic.projectiveFamilyContent_tendsto_zero`: the content of a projective
  family of probability measures on standard Borel spaces tends to `0` along every decreasing
  sequence of measurable cylinders with empty intersection.
* `AnalysisBase.Stochastic.exists_isProjectiveLimit`: Kolmogorov's extension theorem for
  projective families over any index type.
-/

open MeasureTheory Filter
open scoped Topology

namespace AnalysisBase.Stochastic

section Comap

variable {κ ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- A point of the subproduct over `J.map e`, read as a point of the subproduct over `J`. -/
private def finsetMapRestrict (e : κ ↪ ι) (J : Finset κ) (x : ∀ i : J.map e, X i) :
    ∀ j : J, X (e j) :=
  fun j ↦ x ⟨e j, Finset.mem_map_of_mem e j.2⟩

/-- Reading a point of the subproduct over `J.map e` on `J` is measurable. -/
private theorem measurable_finsetMapRestrict (e : κ ↪ ι) (J : Finset κ) :
    Measurable (finsetMapRestrict (X := X) e J) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- The laws of a family of measures on the finite subproducts, read on the coordinates in the
range of an embedding `e`. -/
private noncomputable def comapFamily (e : κ ↪ ι) (P : ∀ I : Finset ι, Measure (∀ i : I, X i))
    (J : Finset κ) : Measure (∀ j : J, X (e j)) :=
  (P (J.map e)).map (finsetMapRestrict e J)

/-- The family read through an embedding is again a family of probability measures. -/
private instance isProbabilityMeasure_comapFamily (e : κ ↪ ι)
    (P : ∀ I : Finset ι, Measure (∀ i : I, X i)) [∀ I, IsProbabilityMeasure (P I)]
    (J : Finset κ) : IsProbabilityMeasure (comapFamily e P J) := by
  rw [comapFamily]
  infer_instance

/-- A projective family, read on the coordinates in the range of an embedding, is projective. -/
private theorem isProjectiveMeasureFamily_comapFamily (e : κ ↪ ι)
    {P : ∀ I : Finset ι, Measure (∀ i : I, X i)} (hP : IsProjectiveMeasureFamily P) :
    IsProjectiveMeasureFamily (α := fun j ↦ X (e j)) (comapFamily e P) := by
  intro I J hJI
  have hJI' : J.map e ⊆ I.map e := Finset.map_subset_map.2 hJI
  rw [comapFamily, comapFamily, hP (I.map e) (J.map e) hJI',
    Measure.map_map (measurable_finsetMapRestrict (X := X) e J)
      (Finset.measurable_restrict₂ (X := X) hJI'),
    Measure.map_map (Finset.measurable_restrict₂ (X := fun j ↦ X (e j)) hJI)
      (measurable_finsetMapRestrict (X := X) e I)]
  rfl

end Comap

section Extension

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  [∀ i, StandardBorelSpace (X i)] {P : ∀ I : Finset ι, Measure (∀ i : I, X i)}
  [∀ I, IsProbabilityMeasure (P I)]

/-- The content of a projective family of probability measures on standard Borel spaces tends to
`0` along a decreasing sequence of measurable cylinders with empty intersection. This adapts
Mathlib's `MeasureTheory.piContent_tendsto_zero` from products of measures to projective
families. -/
theorem projectiveFamilyContent_tendsto_zero (hP : IsProjectiveMeasureFamily P)
    {A : ℕ → Set (∀ i, X i)} (A_mem : ∀ n, A n ∈ measurableCylinders X) (A_anti : Antitone A)
    (A_inter : ⋂ n, A n = ∅) :
    Tendsto (fun n ↦ projectiveFamilyContent hP (A n)) atTop (𝓝 0) := by
  have : ∀ i, Nonempty (X i) := fun i ↦
    have ⟨x⟩ := nonempty_of_isProbabilityMeasure (P {i})
    ⟨x ⟨i, Finset.mem_singleton_self i⟩⟩
  choose s S mS A_eq using fun n ↦ (mem_measurableCylinders (A n)).1 (A_mem n)
  -- The sequence only depends on the countable set `u` of coordinates.
  let u : Set ι := ⋃ n, (s n : Set ι)
  have hsu (n : ℕ) {i : ι} (hi : i ∈ s n) : i ∈ u := Set.mem_iUnion.2 ⟨n, hi⟩
  have : Countable u := (Set.countable_iUnion fun n ↦ (s n).countable_toSet).to_subtype
  let e : u ↪ ι := Function.Embedding.subtype (· ∈ u)
  -- On the product indexed by `u`, the family has a projective limit `ν`.
  obtain ⟨ν, hν1, hν⟩ := Upstream.exists_isProjectiveLimit_of_countable
    (X := fun j : u ↦ X (e j)) (comapFamily e P) (isProjectiveMeasureFamily_comapFamily e hP)
  classical
  -- `A n`, read on the product indexed by `u`, is the cylinder over `t n` with base `T n`.
  let t (n : ℕ) : Finset u := (s n).subtype (· ∈ u)
  let g (n : ℕ) : (∀ j : t n, X (e j)) → ∀ i : s n, X i :=
    fun z i ↦ z ⟨⟨i.1, hsu n i.2⟩, Finset.mem_subtype.2 i.2⟩
  have mg (n : ℕ) : Measurable (g n) := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  let T (n : ℕ) : Set (∀ j : t n, X (e j)) := g n ⁻¹' S n
  have mT (n : ℕ) : MeasurableSet (T n) := mg n (mS n)
  have hcont (n : ℕ) : projectiveFamilyContent hP (A n) = ν (cylinder (t n) (T n)) := by
    have h : A n = cylinder ((t n).map e) (finsetMapRestrict e (t n) ⁻¹' T n) := by
      rw [A_eq n]; rfl
    rw [projectiveFamilyContent_congr hP (A n) h (measurable_finsetMapRestrict e (t n) (mT n)),
      hν.measure_cylinder _ (mT n), comapFamily,
      Measure.map_apply (measurable_finsetMapRestrict e (t n)) (mT n)]
  -- The cylinders over the `t n` are the preimages of the `A n` under the extension map `f`, so
  -- they decrease to the empty set.
  let f : (∀ j : u, X (e j)) → ∀ i, X i :=
    fun y i ↦ if hi : i ∈ u then y ⟨i, hi⟩ else Classical.ofNonempty
  have hB (n : ℕ) (y : ∀ j : u, X (e j)) : y ∈ cylinder (t n) (T n) ↔ f y ∈ A n := by
    have : (s n).restrict (f y) = g n ((t n).restrict y) := by
      funext i
      exact dite_eq_left (hsu n i.2)
    rw [A_eq n, mem_cylinder, mem_cylinder, this]
    rfl
  have B_anti : Antitone fun n ↦ cylinder (α := fun j : u ↦ X (e j)) (t n) (T n) :=
    fun m n hmn y hy ↦ (hB m y).2 (A_anti hmn ((hB n y).1 hy))
  have B_inter : ⋂ n, cylinder (α := fun j : u ↦ X (e j)) (t n) (T n) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ ?_
    have : f y ∈ ⋂ n, A n := Set.mem_iInter.2 fun n ↦ (hB n y).1 (Set.mem_iInter.1 hy n)
    rwa [A_inter] at this
  have h := tendsto_measure_iInter_atTop (μ := ν)
    (fun n ↦ (MeasurableSet.cylinder (α := fun j : u ↦ X (e j)) (t n) (mT n)).nullMeasurableSet)
    B_anti
    ⟨0, measure_ne_top _ _⟩
  rw [B_inter, measure_empty] at h
  exact (tendsto_congr hcont).2 h

end Extension

/-- **Kolmogorov's extension theorem for projective families.** Over any index type `ι`, a
projective family of probability measures on the finite subproducts of standard Borel spaces is the
family of finite-dimensional marginals of a probability measure on the whole product, with its
product σ-algebra (Øksendal, Theorem 2.1.5). The measure is the Carathéodory extension of the
content `projectiveFamilyContent hP`, which is σ-subadditive by
`projectiveFamilyContent_tendsto_zero`. -/
theorem exists_isProjectiveLimit {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] (P : ∀ I : Finset ι, Measure (∀ i : I, X i))
    [∀ I, IsProbabilityMeasure (P I)] (hP : IsProjectiveMeasureFamily P) :
    ∃ μ : Measure (∀ i, X i), IsProbabilityMeasure μ ∧ IsProjectiveLimit μ P := by
  have hsub : (projectiveFamilyContent hP).IsSigmaSubadditive :=
    isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRing_measurableCylinders
      fun _ hf hf_Union hf' ↦ addContent_iUnion_eq_sum_of_tendsto_zero
        isSetRing_measurableCylinders (projectiveFamilyContent hP)
        (fun _ _ ↦ projectiveFamilyContent_ne_top hP)
        (fun _ ↦ projectiveFamilyContent_tendsto_zero hP) hf hf_Union hf'
  let μ := (projectiveFamilyContent hP).measure isSetSemiring_measurableCylinders
    generateFrom_measurableCylinders.ge hsub
  have hμ : IsProjectiveLimit μ P := by
    intro I
    ext s hs
    rw [Measure.map_apply (Finset.measurable_restrict I) hs, AddContent.measure_eq, ← cylinder,
      projectiveFamilyContent_cylinder hP hs]
    · exact generateFrom_measurableCylinders.symm
    · exact cylinder_mem_measurableCylinders _ _ hs
  exact ⟨μ, hμ.isProbabilityMeasure, hμ⟩

end AnalysisBase.Stochastic
