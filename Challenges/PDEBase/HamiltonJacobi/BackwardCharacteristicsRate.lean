/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem
import PDEBase.Spec.HamiltonJacobi.Characteristics

/-!
# Challenge: rates for the large-time average of backward characteristics

Open targets for Theorem 6.17 and Corollary 6.18 of Hung V. Tran, *Hamilton–Jacobi Equations:
Theory and Applications* (`chapter-convextorus.tex`, lines 845–920). The solution module
`PDEBase.HamiltonJacobi.BackwardCharacteristicsRate` does not exist yet.

`H` is `ℤⁿ`-periodic and coercive (`IsPeriodicCoerciveHamiltonian`) and satisfies the condition
`eq: H Tonelli` (`IsTonelliHamiltonian`); `v` is a continuous periodic solution of the cell
problem at `p`, and `ξ` a backward characteristic of `v` from `x`.
-/

set_option autoImplicit false

open Set Filter Topology Metric AnalysisBase.Domains Asymptotics
open scoped RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

/-- **Theorem 6.17** (Tran, `thm: quantitative large time average of backward characteristics`,
`chapter-convextorus.tex`, statement lines 845–854, proof lines 857–881). Let `H` be periodic,
coercive and Tonelli. Assume that `H̄` is twice differentiable at `p`, in the sense of a
second-order Taylor expansion `H̄(q) = H̄(p) + g · (q - p) + ½ A(q - p, q - p) + o(|q - p|²)`; then
`g = DH̄(p)`. Let `v` be a continuous periodic solution of the cell problem at `p` and `ξ` a
backward characteristic of `v`. Then there is `C` with
`|(ξ(t) - ξ(0))/t - DH̄(p)| ≤ C / |t|^{1/2}` for all `t < 0`. The book's `C` depends on `H`, `H̄`
and `p` only, so it is chosen before `v`, `x` and `ξ`; here it may also depend on the expansion
data `g` and `A`, which `H̄` and `p` determine.

The book prints `ξ(t)/t` in place of `(ξ(t) - ξ(0))/t`. That is false for `t` near `0` when
`ξ(0) ≠ 0`, since `|ξ(t)/t|` grows like `|ξ(0)|/|t|`; the proof bounds
`(ξ(t) - ξ(0))/t` (misprint 50 of `paper_registry/misprints/Tran2021.md`). Twice differentiable is
read in the sense of Alexandrov's theorem, which the book invokes (line 840): a second-order
expansion at `p`, weaker than Fréchet differentiability of `DH̄` at `p`. -/
theorem backwardCharacteristic_rate_of_secondOrder {n : ℕ} {θ : ℝ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    {p g : EuclideanSpace ℝ (Fin n)}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (h2 : (fun q => effectiveHamiltonian hH q - effectiveHamiltonian hH p - ⟪g, q - p⟫
      - (1 / 2) * A (q - p) (q - p)) =o[𝓝 p] (fun q => ‖q - p‖ ^ 2)) :
    ∃ C : ℝ, ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
      (ξ : ℝ → EuclideanSpace ℝ (Fin n)),
      Continuous v → IsPeriodic v → IsCellSolution H p (effectiveHamiltonian hH p) v →
      IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ →
      ∀ t : ℝ, t < 0 → ‖t⁻¹ • (ξ t - ξ 0) - g‖ ≤ C / Real.sqrt (-t) := by
  sorry

/-- **Corollary 6.18** (Tran, `cor: quantitative large time average of backward characteristics`,
`chapter-convextorus.tex`, statement lines 883–892, proof lines 895–918). Let `H` be periodic,
coercive and Tonelli, and assume that `H̄` is affine near `p`: `H̄(q) = H̄(p) + g · (q - p)` on a
ball around `p`, so that `g = DH̄(p)`. Let `v` be a continuous periodic solution of the cell
problem at `p` and `ξ` a backward characteristic of `v`. Then there is `C`, depending on `H`, `H̄`
and `p` only and so chosen before `v`, `x` and `ξ`, with `|(ξ(t) - ξ(0))/t - DH̄(p)| ≤ C / |t|` for
all `t < 0`. The book's "linear in a neighborhood" means affine, as its proof shows.

The book prints `ξ(t)/t` for `x ∈ 𝕋ⁿ`, that is for `x` in the unit cube `[0, 1]ⁿ`. Here `x ∈ ℝⁿ`
is any lift, and the uncentered quotient cannot have a constant independent of `x` over all lifts:
`ξ + k` is a backward characteristic from `x + k` for every `k ∈ ℤⁿ`. The two forms agree: for `x`
in the unit cube they differ by `|ξ(0)/t| ≤ √n/|t|`, and the centered quotient does not change
under integer translations. The proof bounds the centered quotient (lines 899–915). -/
theorem backwardCharacteristic_rate_of_affine {n : ℕ} {θ : ℝ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    {p g : EuclideanSpace ℝ (Fin n)}
    (haff : ∃ r > 0, ∀ q ∈ ball p r,
      effectiveHamiltonian hH q = effectiveHamiltonian hH p + ⟪g, q - p⟫) :
    ∃ C : ℝ, ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
      (ξ : ℝ → EuclideanSpace ℝ (Fin n)),
      Continuous v → IsPeriodic v → IsCellSolution H p (effectiveHamiltonian hH p) v →
      IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ →
      ∀ t : ℝ, t < 0 → ‖t⁻¹ • (ξ t - ξ 0) - g‖ ≤ C / (-t) := by
  sorry

end PDEBase.HamiltonJacobi
