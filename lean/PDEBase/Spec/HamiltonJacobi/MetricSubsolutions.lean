/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Specification: maximal subsolutions with a vertex and the metric function `m_μ`

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Section 2.6 (`chapter2-HJ.tex`,
lines 1461–1629). The definitions were moved here unchanged from
`PDEBase.HamiltonJacobi.MetricSubsolutions` on 10 December 2026 (`docs/SPEC_CHANGES.md`).

## Main definitions

* `PDEBase.HamiltonJacobi.globalLipschitzSubsolutions`: Lipschitz subsolutions of `H(x, Dv) = μ`.
* `PDEBase.HamiltonJacobi.admissibleSubsolutionLevels`, `criticalSubsolutionLevel`: the levels
  `μ` with such a subsolution, and their infimum `μ_*`.
* `PDEBase.HamiltonJacobi.metricSubsolution`: Definition 2.44, `m_μ(x, y)`.
* `PDEBase.HamiltonJacobi.maximalSubsolution`: `m_μ(x) = m_μ(x, 0)` (Definition 2.38, by
  Corollary 2.41).
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- Global Lipschitz static viscosity subsolutions of `H(x, Dv) = μ` on `ℝⁿ`
(Tran, `chapter2-HJ.tex`, lines 1528–1530, 1625). -/
def globalLipschitzSubsolutions {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {v | (∃ K : NNReal, LipschitzWith K v) ∧
       IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - μ) v}

/-- Set of levels `μ ∈ ℝ` for which `H(x, Dv) = μ` on `ℝⁿ` admits a globally Lipschitz static
viscosity subsolution (Tran, `chapter2-HJ.tex`, lines 1480–1484). -/
def admissibleSubsolutionLevels {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Set ℝ :=
  {μ | (globalLipschitzSubsolutions H μ).Nonempty}

/-- Critical subsolution level `μ_* = inf {μ | ∃ v ∈ Lip(ℝⁿ), H(x, Dv) ≤ μ}`
(Tran, `chapter2-HJ.tex`, lines 1480–1484). -/
def criticalSubsolutionLevel {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  sInf (admissibleSubsolutionLevels H)

/-- **Definition 2.44 (`m_μ(x, y)`)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 1621–1627):
`m_μ(x, y) = sup {v(x) - v(y) | v ∈ Lip(ℝⁿ), H(·, Dv) ≤ μ in ℝⁿ}`. -/
def metricSubsolution {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v x - v y) '' globalLipschitzSubsolutions H μ)

/-- **Definition 2.38 (`m_μ(x) = m_μ(x, 0)`)** (Tran, `chapter2-HJ.tex`, lines 1485–1491,
1629): maximal subsolution with vertex at the origin. -/
def maximalSubsolution {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  metricSubsolution H μ x 0

end PDEBase.HamiltonJacobi

end
