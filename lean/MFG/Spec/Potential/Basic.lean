/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Spec.Domains.Torus
import AnalysisBase.Spec.Sobolev.Cylinder

/-!
# Specification: functionals and derivatives for potential mean-field games

Definitions only. This file is part of the trusted specification layer.

## Main definitions

* `MFG.Potential.perspective`: the extended-real perspective `Φ(m, w) = m L(-w / m)` for `m > 0`,
  `0` at `(0, 0)` and `⊤` otherwise (Gomes and Ricciardi 2026, Section 2.2, Definition 2.4).
* `MFG.Potential.halfLineExtend`: a scalar function on `ℝ` extended by `⊤` on `(-∞, 0)`.
* `MFG.Potential.hamiltonianLagrangian`: the Fenchel conjugate Lagrangian of a real Hamiltonian
  on a real inner product space.
* `MFG.Potential.c1SpaceGrad`, `MFG.Potential.smoothTorusGrad` and
  `MFG.Potential.smoothTorusLaplacian`: the spatial gradient of a `C¹` periodic cylinder test, and
  the gradient and Laplacian of a smooth periodic torus test.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

section Defect

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology
open AnalysisBase.Convex

namespace MFG.Potential

open Classical in
/-- Extended-real perspective functional of an `EReal`-valued Lagrangian `L`, with the
mean-field game momentum-flux sign convention `Φ(m, w) = m L(-w / m)` for `m > 0`, `0` at
`(0, 0)`, and `⊤` otherwise.

Source: Gomes & Ricciardi (`gomesTimeDependentFirstOrder2024`), §2.2, Definition 2.4, p. 7
(where `Ψ_H(m, w)` is written with `L_H(-w / m)` on `{m > 0}`, `0` on `{m = 0, w = 0}`, and
`+∞` otherwise). Note: intended to unify with `AnalysisBase.Convex.perspective` once Group G5
lands on `main`. -/
noncomputable def perspective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → EReal) (m : ℝ) (w : E) : EReal :=
  if 0 < m then (m : EReal) * L (-m⁻¹ • w)
  else if m = 0 ∧ w = 0 then 0
  else ⊤

/-- Transparent abbreviation extending a scalar coupling primitive `F : ℝ → ℝ` by `⊤` on
`(-∞, 0)` so that `AnalysisBase.Convex.conjugate (halfLineExtend F)` represents the one-sided
supremum `sup_{m ≥ 0} (α m - F m)` of Gomes & Ricciardi (`gomesTimeDependentFirstOrder2024`),
§2.2, eq. (2.9), p. 6. -/
noncomputable abbrev halfLineExtend (F : ℝ → ℝ) (m : ℝ) : EReal :=
  if 0 ≤ m then (F m : EReal) else ⊤

/-- Transparent abbreviation for the Fenchel conjugate Lagrangian of a real Hamiltonian
`H : E → ℝ` on a real inner product space, evaluated via the Riesz pairing `innerSL ℝ`. -/
noncomputable abbrev hamiltonianLagrangian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H : E → ℝ) (v : E) : EReal :=
  conjugate (fun p : E => (H p : EReal)) (innerSL ℝ v)

end MFG.Potential

end Defect

section Tests

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal ContDiff Topology
open AnalysisBase.Convex AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace MFG.Potential

/-- Spatial gradient of a `C¹` periodic cylinder test as a `EuclideanSpace ℝ (Fin d)` vector. -/
noncomputable abbrev c1SpaceGrad {d : ℕ} (φ : C1PeriodicTest d)
    (z : ℝ × UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => φ.spaceDeriv i z)

/-- Spatial gradient of a smooth periodic torus test as a `EuclideanSpace ℝ (Fin d)` vector. -/
noncomputable abbrev smoothTorusGrad {d : ℕ} (φ : SmoothPeriodic d)
    (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => φ.derivToTorus i x)

/-- Classical Laplacian of a smooth periodic torus test evaluated on `UnitAddTorus (Fin d)`. -/
noncomputable abbrev smoothTorusLaplacian {d : ℕ} (φ : SmoothPeriodic d)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ i : Fin d, partialDeriv i (partialDeriv i φ) (torusSection d x)

end MFG.Potential

end Tests
