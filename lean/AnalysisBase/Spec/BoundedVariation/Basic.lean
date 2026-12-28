/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-! # Bounded variation on Euclidean open sets

The definitions use globally defined C¹ tests with compact support contained in the domain.
Openness is a hypothesis of the results using these definitions, rather than a field of the
predicates. The derivative is a finite vector measure extended by zero outside the domain.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

/-- The Euclidean ambient space, with its Euclidean norm and Lebesgue measure. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The derivative in the `i`th Euclidean coordinate direction. -/
noncomputable def coordDeriv {d : ℕ} (f : E d → ℝ) (i : Fin d) (x : E d) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The Euclidean divergence of a vector field. -/
noncomputable def div {d : ℕ} (φ : E d → E d) (x : E d) : ℝ :=
  ∑ i, coordDeriv (fun y => φ y i) i x

/-- A scalar C¹ test whose compact support is contained in the domain. -/
structure ScalarTest (d : ℕ) (Ω : Set (E d)) where
  val : E d → ℝ
  regular : ContDiff ℝ 1 val
  compact : HasCompactSupport val
  inside : tsupport val ⊆ Ω

/-- A compactly supported C¹ vector test bounded by one in Euclidean norm. -/
structure UnitField (d : ℕ) (Ω : Set (E d)) where
  val : E d → E d
  regular : ContDiff ℝ 1 val
  compact : HasCompactSupport val
  inside : tsupport val ⊆ Ω
  bound : ∀ x, ‖val x‖ ≤ 1

/-- Isotropic variation, as the extended nonnegative supremum of divergence pairings. -/
noncomputable def variation {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) : ℝ≥0∞ :=
  ⨆ φ : UnitField d Ω, ENNReal.ofReal (∫ x in Ω, u x * div φ.val x)

/-- A function is BV when it is integrable and has finite variational supremum. -/
def MemBV {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  Integrable u (volume.restrict Ω) ∧ variation Ω u < ⊤

/-- The finite vector measure representing the weak gradient, with no mass outside `Ω`. -/
def HasBVGradient {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ)
    (D : VectorMeasure (E d) (E d)) : Prop :=
  Integrable u (volume.restrict Ω) ∧ D.variation univ < ⊤ ∧
    D.variation Ωᶜ = 0 ∧ ∀ φ : ScalarTest d Ω,
      D.Integrable φ.val ∧ ∀ i : Fin d,
        Integrable (fun x => u x * coordDeriv φ.val i x) (volume.restrict Ω) ∧
        (∫ x in Ω, u x * coordDeriv φ.val i x) = -(∫ᵛ x, φ.val x ∂•D) i

end AnalysisBase.BoundedVariation
