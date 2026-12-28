/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import AnalysisBase.Spec.Sobolev.Cylinder
import MFG.Spec.Uniqueness.Basic
import MFG.Spec.FiniteState.Basic

/-!
# Challenge: Bregman–Lasry–Lions algebraic identity and nonnegativity

Targets from `MFG.Uniqueness.LasryLionsMonotone`, with statements copied verbatim. Every definition
used is in `Spec/`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff BigOperators
open AnalysisBase.Domains

namespace MFG.Uniqueness

/-- **Bregman–Lasry–Lions algebraic identity** (generalizing Gomes–Pimentel–Voskanyan 2016,
Chapter 1, eq. (1.24), printed p. 13, and Ferreira–Gomes–Tada 2021, Proposition 5.4): for any
Hamiltonian `H₀(x, p)` and vector field `DpH₀(x, p)`, the separated Lasry–Lions cross-term equals
the `m₁, m₂`-weighted sum of the two first-order Taylor remainders (Bregman divergences) of
`H₀(x, ·)`. -/
theorem bregman_lasryLions_identity {d : ℕ}
    (H₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (x p₁ p₂ : EuclideanSpace ℝ (Fin d)) (m₁ m₂ : ℝ) :
    (-H₀ x p₁ + H₀ x p₂) * (m₁ - m₂) +
        ∑ i : Fin d, (m₁ * DpH₀ x p₁ i - m₂ * DpH₀ x p₂ i) * (p₁ i - p₂ i) =
      m₁ * (H₀ x p₂ - H₀ x p₁ - ∑ i : Fin d, DpH₀ x p₁ i * (p₂ i - p₁ i)) +
        m₂ * (H₀ x p₁ - H₀ x p₂ - ∑ i : Fin d, DpH₀ x p₂ i * (p₁ i - p₂ i)) := by
  sorry

/-- **Nonnegativity of the separated Lasry–Lions Hamiltonian term** (generalizing
Gomes–Pimentel–Voskanyan 2016, Chapter 1, eq. (1.24), printed p. 13): whenever `m₁, m₂ ≥ 0` and
`H₀(x, ·)` satisfies the supporting-hyperplane convexity inequality with gradient `DpH₀(x, ·)`,
the separated Lasry–Lions cross-term is nonnegative. -/
theorem bregman_lasryLions_nonneg {d : ℕ}
    (H₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (hconv : ∀ x p q : EuclideanSpace ℝ (Fin d),
      0 ≤ H₀ x q - H₀ x p - ∑ i : Fin d, DpH₀ x p i * (q i - p i))
    (x p₁ p₂ : EuclideanSpace ℝ (Fin d)) {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
    0 ≤ (-H₀ x p₁ + H₀ x p₂) * (m₁ - m₂) +
        ∑ i : Fin d, (m₁ * DpH₀ x p₁ i - m₂ * DpH₀ x p₂ i) * (p₁ i - p₂ i) := by
  sorry

/-- **First slice of Lasry–Lions monotonicity** (Ferreira–Gomes–Üçer 2025, Remark 2.2, p. 8;
Gomes–Üçer 2026, Remark 2.1, p. 11): setting `p₁ = p₂ = p` in `IsLasryLionsMonotone` shows that
`m ↦ H x p m` is nonincreasing on `(0, ∞)`. -/
theorem lasryLions_antitone_in_m {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {DpH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d)}
    (hLL : IsLasryLionsMonotone H DpH)
    (x p : EuclideanSpace ℝ (Fin d)) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hle : m₁ ≤ m₂) :
    H x p m₂ ≤ H x p m₁ := by
  sorry

/-- **Second slice of Lasry–Lions monotonicity** (Ferreira–Gomes–Üçer 2025, Remark 2.2, p. 8;
Gomes–Üçer 2026, Remark 2.1, p. 11): setting `m₁ = m₂ = m > 0` in `IsLasryLionsMonotone` shows
that `p ↦ DpH x p m` is a monotone operator on `EuclideanSpace ℝ (Fin d)`. -/
theorem lasryLions_dpH_monotone_in_p {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {DpH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d)}
    (hLL : IsLasryLionsMonotone H DpH)
    (x p₁ p₂ : EuclideanSpace ℝ (Fin d)) {m : ℝ} (hm : 0 < m) :
    0 ≤ ∑ i : Fin d, (DpH x p₁ m i - DpH x p₂ m i) * (p₁ i - p₂ i) := by
  sorry

/-- **Periodic integration by parts for the spatial Laplacian** (used in
Gomes–Pimentel–Voskanyan 2016, Theorem 1.3, printed p. 13): for a `C²` spatially periodic
function `u` and a `C¹` spatially periodic function `v`, integrating `spatialLaplacian u * v`
over `euclideanCell d` shifts one derivative onto `v` with no boundary term. -/
theorem periodic_cell_laplacian_ibp_c2 {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu_per : IsPeriodic u) (hv_per : IsPeriodic v)
    (hu_reg : ContDiff ℝ 2 u) (hv_reg : ContDiff ℝ 1 v) :
    (∫ x in euclideanCell d, spatialLaplacian u x * v x) =
      -(∫ x in euclideanCell d, ∑ i : Fin d, partialDeriv i u x * partialDeriv i v x) := by
  sorry

end MFG.Uniqueness
