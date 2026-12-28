/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-! # Bounded deformation on Euclidean open sets

A vector field `u : ℝ^d → ℝ^d` has bounded deformation on an open set `Ω` when it is integrable
on `Ω` and its symmetric distributional gradient `ε(u) = (Du + Duᵀ)/2` is a bounded measure.
This follows Temam, *Mathematical Problems in Plasticity*, Chapter II, §1, and Temam–Strang,
*Functions of bounded deformation* (1980).

* `SymUnitTensorField d Ω`: smooth symmetric `d × d` tensor fields with compact support in `Ω`
  and Frobenius norm at most one at every point.
* `deformationVariation Ω u`: the supremum over those fields of `∫_Ω ∑ᵢⱼ uᵢ ∂ⱼΦᵢⱼ`, which is
  the total variation `|ε(u)|(Ω)` (Frobenius norm on symmetric tensors).
* `MemBD Ω u`: `u ∈ L¹(Ω; ℝ^d)` and `deformationVariation Ω u < ∞`.
* `bdNorm Ω u`: `‖u‖_{L¹(Ω)} + |ε(u)|(Ω)`, in `[0, ∞]`.
* `SmoothTest d Ω`, `HasBDDerivative Ω u ε`: the measure form, a symmetric family of finite
  signed measures `εᵢⱼ` on `Ω` representing the symmetric gradient against smooth tests.
* `IsRigidMotion r`: `r x = a + B x` with `B` skew-adjoint.

Openness is a hypothesis of the results, not a field of the predicates, as for `MemBV`.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

/-- A smooth symmetric tensor test field: components `Φᵢⱼ` that are `C^∞` with compact support
contained in `Ω`, with `Φᵢⱼ = Φⱼᵢ` and Frobenius norm `∑ᵢⱼ Φᵢⱼ(x)² ≤ 1` at every point. -/
structure SymUnitTensorField (d : ℕ) (Ω : Set (E d)) where
  /-- The components. -/
  val : Fin d → Fin d → E d → ℝ
  smooth : ∀ i j, ContDiff ℝ ∞ (val i j)
  compact : ∀ i j, HasCompactSupport (val i j)
  inside : ∀ i j, tsupport (val i j) ⊆ Ω
  symm : ∀ i j, val i j = val j i
  bound : ∀ x, ∑ i, ∑ j, val i j x ^ 2 ≤ 1

/-- The total deformation `|ε(u)|(Ω)`: the extended nonnegative supremum of the pairings
`∫_Ω ∑ᵢⱼ uᵢ ∂ⱼΦᵢⱼ` over symmetric unit tensor test fields. -/
noncomputable def deformationVariation {d : ℕ} (Ω : Set (E d)) (u : E d → E d) : ℝ≥0∞ :=
  ⨆ Φ : SymUnitTensorField d Ω,
    ENNReal.ofReal (∫ x in Ω, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x)

/-- A vector field has bounded deformation on `Ω` when it is integrable on `Ω` and its total
deformation is finite. -/
def MemBD {d : ℕ} (Ω : Set (E d)) (u : E d → E d) : Prop :=
  Integrable u (volume.restrict Ω) ∧ deformationVariation Ω u < ⊤

/-- The BD norm `‖u‖_{L¹(Ω)} + |ε(u)|(Ω)`, in `[0, ∞]`. -/
noncomputable def bdNorm {d : ℕ} (Ω : Set (E d)) (u : E d → E d) : ℝ≥0∞ :=
  eLpNorm u 1 (volume.restrict Ω) + deformationVariation Ω u

/-- A scalar `C^∞` test function whose compact support is contained in the domain. -/
structure SmoothTest (d : ℕ) (Ω : Set (E d)) where
  /-- The function. -/
  val : E d → ℝ
  smooth : ContDiff ℝ ∞ val
  compact : HasCompactSupport val
  inside : tsupport val ⊆ Ω

/-- The symmetric gradient of `u` on `Ω` is the symmetric family `ε` of finite signed measures,
with no mass outside `Ω`: for every smooth test `φ`,
`∫_Ω (uᵢ ∂ⱼφ + uⱼ ∂ᵢφ)/2 = -∫ φ dεᵢⱼ`. -/
def HasBDDerivative {d : ℕ} (Ω : Set (E d)) (u : E d → E d)
    (ε : Fin d → Fin d → SignedMeasure (E d)) : Prop :=
  Integrable u (volume.restrict Ω) ∧ (∀ i j, ε i j = ε j i) ∧
    (∀ i j, (ε i j).variation univ < ⊤) ∧ (∀ i j, (ε i j).variation Ωᶜ = 0) ∧
    ∀ φ : SmoothTest d Ω, ∀ i j, (ε i j).Integrable φ.val ∧
      (∫ x in Ω, (u x i * coordDeriv φ.val j x + u x j * coordDeriv φ.val i x) / 2) =
        -(∫ᵛ x, φ.val x ∂• ε i j)

/-- A rigid displacement (infinitesimal rigid motion): `r x = a + B x` with `B` skew-adjoint. -/
def IsRigidMotion {d : ℕ} (r : E d → E d) : Prop :=
  ∃ (a : E d) (B : E d →L[ℝ] E d), (∀ x y, ⟪B x, y⟫ = -⟪x, B y⟫) ∧ ∀ x, r x = a + B x

end AnalysisBase.BoundedVariation
