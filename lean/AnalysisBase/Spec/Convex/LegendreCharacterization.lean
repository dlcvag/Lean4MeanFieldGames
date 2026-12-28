/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic

/-!
# Specification: the class and the maps of the characterization of the Legendre transform

Definitions only, part of the trusted specification layer. They are the setting of Appendix C
(`appendix-L-characterization.tex`) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, which follows Artstein-Avidan and Milman. They were moved here unchanged from
`AnalysisBase.Convex.LegendreCharacterizationLemmas.Basic` (`docs/SPEC_CHANGES.md`, 11 December
2026).

## Main definitions

* `AnalysisBase.Convex.CvxClass`: the class `Cvx(ℝⁿ)`.
* `AnalysisBase.Convex.IsOrderReversingInvolution`: an order-reversing involution of `Cvx(ℝⁿ)`.
* `AnalysisBase.Convex.convexEnvelopeInf`: the convex envelope `ˇinf_α f_α` of an infimum.
* `AnalysisBase.Convex.deltaFn`, `AnalysisBase.Convex.affineFn`: the functions `D_z + c` and
  `l_a + s`.
* `AnalysisBase.Convex.euclideanLegendre`: the Legendre transform `φ*` on `ℝⁿ`.
* `AnalysisBase.Convex.matMulVec`: a matrix acting on `ℝⁿ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology Matrix
open scoped Affine

namespace AnalysisBase.Convex

/-- The Artstein-Avidan–Milman class `Cvx(ℝⁿ)` (`appendix-L-characterization.tex`, lines 20–21):
lower semicontinuous convex functions `φ : ℝⁿ → EReal` that either never take `⊥` or are
identically `⊥`. -/
def CvxClass (n : ℕ) : Set (EuclideanSpace ℝ (Fin n) → EReal) :=
  {φ | ERealConvex φ ∧ LowerSemicontinuous φ ∧ ((∀ x, φ x ≠ ⊥) ∨ φ = fun _ => ⊥)}

/-- An order-reversing involution on `CvxClass n` (`appendix-L-characterization.tex`,
lines 38–42). -/
def IsOrderReversingInvolution {n : ℕ}
    (T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)) : Prop :=
  (∀ {φ}, φ ∈ CvxClass n → T φ ∈ CvxClass n) ∧
  (∀ {φ}, φ ∈ CvxClass n → T (T φ) = φ) ∧
  (∀ {φ ψ}, φ ∈ CvxClass n → ψ ∈ CvxClass n → φ ≤ ψ → T ψ ≤ T φ)

/-- The lower semicontinuous convex envelope of the pointwise infimum of a family `f`,
denoted `ˇinf_α f_α` in `appendix-L-characterization.tex` (line 53). -/
noncomputable def convexEnvelopeInf {n : ℕ} {ι : Type*}
    (f : ι → EuclideanSpace ℝ (Fin n) → EReal) : EuclideanSpace ℝ (Fin n) → EReal :=
  fun x => ⨆ (g : {g : EuclideanSpace ℝ (Fin n) → EReal // g ∈ CvxClass n ∧ ∀ α, g ≤ f α}), g.1 x

/-- The delta-type function `D_z + c` (`appendix-L-characterization.tex`, lines 90–98):
equals `c` at `z` and `+∞` elsewhere. -/
noncomputable def deltaFn {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    EuclideanSpace ℝ (Fin n) → EReal :=
  fun x => by classical exact if x = z then (c : EReal) else ⊤

/-- The affine function `l_a + s` (`appendix-L-characterization.tex`, line 238):
`x ↦ ⟪a, x⟫_ℝ + s`. -/
noncomputable def affineFn {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    EuclideanSpace ℝ (Fin n) → EReal :=
  fun x => ((inner ℝ a x + s : ℝ) : EReal)

/-- The Legendre–Fenchel transform on `EuclideanSpace ℝ (Fin n)`, defined via the library's
`AnalysisBase.Convex.conjugate` and `InnerProductSpace.toDual`. -/
noncomputable def euclideanLegendre {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  conjugate φ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x)

/-- Action of an `n × n` real matrix on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def matMulVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (B.mulVec (EuclideanSpace.equiv (Fin n) ℝ x))

end AnalysisBase.Convex
