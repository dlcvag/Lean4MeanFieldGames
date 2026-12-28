/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Challenge: Stationary first-order energy and ergodic-constant estimates

Targets from D. Gomes, E. Pimentel, and V. Voskanyan, *Regularity Theory for Mean-Field Game
Systems* (`GPV`), Section 6.1, printed p. 62:

* `MFG.StationaryExistence.ergodicConstant_le_sSup`: Proposition 6.1, upper bound on the ergodic
  constant.
* `MFG.StationaryExistence.stationary_first_order_energy_bound`: Proposition 6.3, stationary
  first-order (Lasry–Lions) energy estimate.
* `MFG.StationaryExistence.abs_ergodicConstant_le`: Corollary 6.4, two-sided bound on the ergodic
  constant.
-/

open MeasureTheory Set AnalysisBase.Domains
open scoped BigOperators

namespace MFG.StationaryExistence

/-- **Proposition 6.1** (`GPV`, Section 6.1, printed p. 62): upper bound on the ergodic constant
`Hbar ≤ sSup (Set.range V)` for a classical periodic solution of the stationary Hamilton–Jacobi
equation with `ε ≥ 0`, `m > 0`, and `F ≥ 0` on `(0, ∞)`. -/
theorem ergodicConstant_le_sSup {d : ℕ} {ε Hbar : ℝ} (hε : 0 ≤ ε)
    (V u m : SmoothPeriodic d) (F : ℝ → ℝ)
    (hm_pos : ∀ x, 0 < m x)
    (hF_nonneg : ∀ s > 0, 0 ≤ F s)
    (hHJ : ∀ x,
      -ε * (∑ i : Fin d, partialDeriv i (partialDeriv i u) x) +
        (1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2) + V x =
        F (m x) + Hbar) :
    Hbar ≤ sSup (Set.range V) := by
  sorry

/-- **Proposition 6.3** (`GPV`, Section 6.1, printed p. 62): stationary first-order (Lasry–Lions)
energy estimate bounding the weighted Dirichlet energy and coupling integral by `CF + 2 * MV`. -/
theorem stationary_first_order_energy_bound {d : ℕ} {ε Hbar CF MV : ℝ}
    (V u m : SmoothPeriodic d) (F : ℝ → ℝ)
    (hF_cont : ContinuousOn F (Set.Ioi 0))
    (hm_pos : ∀ x, 0 < m x)
    (hm_mass : (∫ x in euclideanCell d, m x) = 1)
    (hHJ : ∀ x,
      -ε * (∑ i : Fin d, partialDeriv i (partialDeriv i u) x) +
        (1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2) + V x =
        F (m x) + Hbar)
    (hFP : ∀ x,
      -ε * (∑ i : Fin d, partialDeriv i (partialDeriv i m) x) -
        (∑ i : Fin d, partialDeriv i (fun y => m y * partialDeriv i u y) x) = 0)
    (hV_bdd : ∀ x, |V x| ≤ MV)
    (hF_cond : (∫ x in euclideanCell d, F (m x)) ≤
      CF + (1 / 2 : ℝ) * ∫ x in euclideanCell d, m x * F (m x)) :
    (∫ x in euclideanCell d,
      ((1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2) * (1 + m x) +
        (1 / 2 : ℝ) * (m x * F (m x)))) ≤
      CF + 2 * MV := by
  sorry

/-- **Corollary 6.4** (`GPV`, Section 6.1, printed p. 62): two-sided bound
`|Hbar| ≤ 2 * CF + 3 * MV` on the ergodic constant of a classical periodic stationary
mean-field game solution. -/
theorem abs_ergodicConstant_le {d : ℕ} {ε Hbar CF MV : ℝ} (hε : 0 ≤ ε)
    (V u m : SmoothPeriodic d) (F : ℝ → ℝ)
    (hF_cont : ContinuousOn F (Set.Ioi 0))
    (hm_pos : ∀ x, 0 < m x)
    (hm_mass : (∫ x in euclideanCell d, m x) = 1)
    (hF_nonneg : ∀ s > 0, 0 ≤ F s)
    (hHJ : ∀ x,
      -ε * (∑ i : Fin d, partialDeriv i (partialDeriv i u) x) +
        (1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2) + V x =
        F (m x) + Hbar)
    (hFP : ∀ x,
      -ε * (∑ i : Fin d, partialDeriv i (partialDeriv i m) x) -
        (∑ i : Fin d, partialDeriv i (fun y => m y * partialDeriv i u y) x) = 0)
    (hV_bdd : ∀ x, |V x| ≤ MV)
    (hF_cond : (∫ x in euclideanCell d, F (m x)) ≤
      CF + (1 / 2 : ℝ) * ∫ x in euclideanCell d, m x * F (m x)) :
    |Hbar| ≤ 2 * CF + 3 * MV := by
  sorry

end MFG.StationaryExistence
