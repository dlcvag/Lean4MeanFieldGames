/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Specification: Lasry–Lions monotonicity and classical spatial derivatives

Definitions only. This file is part of the trusted specification layer.

## Main definitions

* `MFG.Uniqueness.IsLasryLionsMonotone`: the pointwise joint monotonicity condition `(hmon)` of
  Lasry and Lions for a non-separated Hamiltonian `H(x, p, m)` with momentum derivative `DpH`.
* `MFG.Uniqueness.spatialLaplacian`: the classical Laplacian `∑ i, ∂ᵢ(∂ᵢ u)(x)` on `ℝᵈ`.
* `MFG.Uniqueness.spatialGrad`: the classical gradient `(∂₁ u(x), …, ∂_d u(x))` in
  `EuclideanSpace ℝ (Fin d)`.

The partial derivatives are `AnalysisBase.Domains.partialDeriv`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff BigOperators
open AnalysisBase.Domains

namespace MFG.Uniqueness

noncomputable section

/-- Non-separated pointwise Lasry–Lions monotonicity condition `(hmon)`, for every `x` and for
densities in `(0, ∞)`.

Source: Ferreira–Gomes–Üçer (2025, revised manuscript), Assumption 2.2, eq. (2.1), p. 5, stated
there for a.e. `x` and `m₁, m₂ > 0`; Gomes–Üçer (2026), Assumption 1, eq. (2.1), p. 5, is the
time-dependent version, for `m₁, m₂ ≥ 0`. -/
def IsLasryLionsMonotone {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (DpH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (x p₁ p₂ : EuclideanSpace ℝ (Fin d)) (m₁ m₂ : ℝ), 0 < m₁ → 0 < m₂ →
    0 ≤ (-H x p₁ m₁ + H x p₂ m₂) * (m₁ - m₂) +
      ∑ i : Fin d, (m₁ * DpH x p₁ m₁ i - m₂ * DpH x p₂ m₂ i) * (p₁ i - p₂ i)

/-- Classical spatial Laplacian `∑ i, ∂ᵢ(∂ᵢ u)(x)` in Euclidean coordinates on `ℝᵈ`. -/
def spatialLaplacian {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, partialDeriv i (partialDeriv i u) x

/-- Classical Euclidean spatial gradient `x ↦ (∂₁ u(x), …, ∂_d u(x))` in
`EuclideanSpace ℝ (Fin d)`. -/
def spatialGrad {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => partialDeriv i u x)

end

end MFG.Uniqueness
