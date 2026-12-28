/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: radial Hamiltonian profiles with several wells

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Section 4.6, the first general radial case
(`chapter-periodic.tex`, lines 2044–2073): a profile `φ` on `[0, ∞)` that alternately increases
and decreases between the points `0 = s₀ < s₁ < … < s₂ₘ`, with decreasing local minima and
increasing local maxima, and the monotone branches `φ₀, …, φ₂ₘ` built from it. The Hamiltonian is
`H(p) = φ(|p|)`. These are the hypotheses of Theorem 4.35 and Remark 4.36.

## Main definitions

* `PDEBase.HamiltonJacobi.IsRadialWellProfile`: display `eq: H bar nonconvex general radial 1`.
* `PDEBase.HamiltonJacobi.IsRadialWellBranches`: the construction of `φ₀, …, φ₂ₘ`. -/

set_option autoImplicit false

open Set Filter

namespace PDEBase.HamiltonJacobi

/-- **A radial profile with `m` wells** (Tran, `chapter-periodic.tex`, lines 2044–2054, display
`eq: H bar nonconvex general radial 1`): `m ≥ 1`, `0 = s 0 < s 1 < … < s (2m)`, `φ` is continuous
on `[0, ∞)`, strictly increasing on `[s (2i), s (2i+1)]` for `i < m` and on `[s (2m), ∞)`,
strictly decreasing on `[s (2i+1), s (2i+2)]` for `i < m`, the local minima decrease,
`φ (s 0) > φ (s 2) > … > φ (s (2m))`, the local maxima increase,
`φ (s 1) < φ (s 3) < … < φ (s (2m-1))`, and `φ (r) → ∞` as `r → ∞` (the book's
`φ(s₂ₘ₊₁) = ∞` with `s₂ₘ₊₁ = ∞`). The book writes open intervals of monotonicity; for a
continuous `φ` the closed ones say the same. -/
structure IsRadialWellProfile (m : ℕ) (s : ℕ → ℝ) (φ : ℝ → ℝ) : Prop where
  one_le : 1 ≤ m
  s_zero : s 0 = 0
  s_lt : ∀ i < 2 * m, s i < s (i + 1)
  continuousOn : ContinuousOn φ (Ici 0)
  strictMonoOn : ∀ i < m, StrictMonoOn φ (Icc (s (2 * i)) (s (2 * i + 1)))
  strictMonoOn_last : StrictMonoOn φ (Ici (s (2 * m)))
  strictAntiOn : ∀ i < m, StrictAntiOn φ (Icc (s (2 * i + 1)) (s (2 * i + 2)))
  min_lt : ∀ i < m, φ (s (2 * i + 2)) < φ (s (2 * i))
  max_lt : ∀ i, i + 1 < m → φ (s (2 * i + 1)) < φ (s (2 * i + 3))
  tendsto_atTop : Tendsto φ atTop atTop

/-- **The monotone branches of a radial profile** (Tran, `chapter-periodic.tex`,
lines 2058–2065): for `i ≤ m`, `φs (2i)` is continuous and strictly increasing on `[0, ∞)`, equal
to `φ` on `[s (2i), s (2i+1)]` (on `[s (2m), ∞)` when `i = m`), tends to `+∞`, and
`φs (2i) ≥ φs (2i+2)` on `[0, ∞)` for `i < m`; for `i < m`, `φs (2i+1)` is continuous and strictly
decreasing on `[0, ∞)`, equal to `φ` on `[s (2i+1), s (2i+2)]`, tends to `-∞`, and
`φs (2i+1) ≤ φs (2i+3)` on `[0, ∞)` for `i + 1 < m`. -/
structure IsRadialWellBranches (m : ℕ) (s : ℕ → ℝ) (φ : ℝ → ℝ) (φs : ℕ → ℝ → ℝ) : Prop where
  continuousOn_even : ∀ i ≤ m, ContinuousOn (φs (2 * i)) (Ici 0)
  strictMonoOn_even : ∀ i ≤ m, StrictMonoOn (φs (2 * i)) (Ici 0)
  eqOn_even : ∀ i < m, EqOn (φs (2 * i)) φ (Icc (s (2 * i)) (s (2 * i + 1)))
  eqOn_last : EqOn (φs (2 * m)) φ (Ici (s (2 * m)))
  tendsto_even : ∀ i ≤ m, Tendsto (φs (2 * i)) atTop atTop
  even_le : ∀ i < m, ∀ r, 0 ≤ r → φs (2 * i + 2) r ≤ φs (2 * i) r
  continuousOn_odd : ∀ i < m, ContinuousOn (φs (2 * i + 1)) (Ici 0)
  strictAntiOn_odd : ∀ i < m, StrictAntiOn (φs (2 * i + 1)) (Ici 0)
  eqOn_odd : ∀ i < m, EqOn (φs (2 * i + 1)) φ (Icc (s (2 * i + 1)) (s (2 * i + 2)))
  tendsto_odd : ∀ i < m, Tendsto (φs (2 * i + 1)) atTop atBot
  odd_le : ∀ i, i + 1 < m → ∀ r, 0 ≤ r → φs (2 * i + 1) r ≤ φs (2 * i + 3) r

end PDEBase.HamiltonJacobi
