/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Finite Borel measures are determined by closed rectangles

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 1.5 (p. 8).

Two finite Borel measures `μ`, `ν` on `ℝⁿ` with `μ R = ν R` for every closed rectangle
`R = {x | aᵢ ≤ xᵢ ≤ bᵢ (i = 1, …, n)}` with `-∞ ≤ aᵢ ≤ bᵢ ≤ ∞` are equal. As in the book the
endpoints are extended reals, so unbounded rectangles are allowed; the endpoints are `EReal`, and
the condition `aᵢ ≤ xᵢ ≤ bᵢ` is read in `EReal` (it is empty when `aᵢ > bᵢ`, which causes no
harm). The statement is given for `Fin n → ℝ` and for `EuclideanSpace ℝ (Fin n)`.
-/

namespace AnalysisBase.Lp

open MeasureTheory MeasurableSpace Set

/-- The family of closed rectangles of `Fin n → ℝ` with endpoints in `[-∞, ∞]`. -/
private def rectFamily (n : ℕ) : Set (Set (Fin n → ℝ)) :=
  {S | ∃ a b : Fin n → EReal, S = {x | ∀ i, a i ≤ (x i : EReal) ∧ (x i : EReal) ≤ b i}}

private lemma isPiSystem_rectFamily (n : ℕ) : IsPiSystem (rectFamily n) := by
  rintro _ ⟨a, b, rfl⟩ _ ⟨a', b', rfl⟩ _
  refine ⟨a ⊔ a', b ⊓ b', ?_⟩
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, Pi.sup_apply, Pi.inf_apply, sup_le_iff, le_inf_iff]
  constructor
  · rintro ⟨h, h'⟩ i
    exact ⟨⟨(h i).1, (h' i).1⟩, (h i).2, (h' i).2⟩
  · intro h
    exact ⟨fun i => ⟨(h i).1.1, (h i).2.1⟩, fun i => ⟨(h i).1.2, (h i).2.2⟩⟩

private lemma borel_eq_generateFrom_rectFamily (n : ℕ) :
    (inferInstance : MeasurableSpace (Fin n → ℝ)) = generateFrom (rectFamily n) := by
  apply le_antisymm
  · -- every coordinate is measurable for the generated σ-algebra
    have hcoord : ∀ i : Fin n,
        Measurable[generateFrom (rectFamily n), inferInstance] (fun x : Fin n → ℝ => x i) := by
      intro i
      refine measurable_of_Iic fun c => ?_
      refine measurableSet_generateFrom ⟨fun j => ⊥, fun j => if j = i then (c : EReal) else ⊤, ?_⟩
      ext x
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
      constructor
      · intro h j
        by_cases hji : j = i
        · subst hji; simpa using h
        · simp [hji]
      · intro h
        simpa using (h i).2
    exact iSup_le fun i => (hcoord i).comap_le
  · refine generateFrom_le ?_
    rintro _ ⟨a, b, rfl⟩
    have : {x : Fin n → ℝ | ∀ i, a i ≤ (x i : EReal) ∧ (x i : EReal) ≤ b i} =
        ⋂ i, ({x : Fin n → ℝ | a i ≤ (x i : EReal)} ∩ {x | (x i : EReal) ≤ b i}) := by
      ext x; simp
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.inter ?_ ?_
    · exact measurableSet_le measurable_const (by fun_prop)
    · exact measurableSet_le (by fun_prop) measurable_const

/-- **Borel measures and rectangles** (Evans–Gariepy, Theorem 1.5, p. 8). Two finite Borel
measures on `ℝⁿ = Fin n → ℝ` that agree on all closed rectangles
`{x | aᵢ ≤ xᵢ ≤ bᵢ (i = 1, …, n)}`, `-∞ ≤ aᵢ ≤ bᵢ ≤ ∞`, are equal. -/
theorem measure_ext_of_closedRectangles {n : ℕ} (μ ν : Measure (Fin n → ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b : Fin n → EReal,
      μ {x | ∀ i, a i ≤ (x i : EReal) ∧ (x i : EReal) ≤ b i} =
        ν {x | ∀ i, a i ≤ (x i : EReal) ∧ (x i : EReal) ≤ b i}) :
    μ = ν := by
  refine ext_of_generate_finite (rectFamily n) (borel_eq_generateFrom_rectFamily n)
    (isPiSystem_rectFamily n) ?_ ?_
  · rintro _ ⟨a, b, rfl⟩
    exact h a b
  · have := h (fun _ => ⊥) (fun _ => ⊤)
    simpa using this

/-- **Borel measures and rectangles** on `EuclideanSpace ℝ (Fin n)` (Evans–Gariepy,
Theorem 1.5, p. 8): the same statement, for the Euclidean model of `ℝⁿ`. -/
theorem measure_ext_of_closedRectangles_euclideanSpace {n : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b : Fin n → EReal,
      μ {x | ∀ i, a i ≤ (x i : EReal) ∧ (x i : EReal) ≤ b i} =
        ν {x | ∀ i, a i ≤ (x i : EReal) ∧ (x i : EReal) ≤ b i}) :
    μ = ν := by
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have key : μ.map e = ν.map e := by
    have : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure (ν.map e) := Measure.isFiniteMeasure_map _ _
    refine measure_ext_of_closedRectangles _ _ fun a b => ?_
    rw [e.map_apply, e.map_apply]
    exact h a b
  simpa using congrArg (fun m => m.map e.symm) key

end AnalysisBase.Lp
