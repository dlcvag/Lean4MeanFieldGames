/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Challenge: Second-order energy estimate for time-dependent mean-field games

Target from Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016),
Proposition 6.10, printed p. 65, for classical spatially periodic solutions of `(6.2)`–`(6.3)` on
the unit torus modeled via `euclideanCell d`.
-/

open MeasureTheory Set AnalysisBase.Domains
open scoped ContDiff

namespace MFG.TimeDependentExistence

/-- **Second-order energy estimate for time-dependent mean-field games** (`GPV`, Proposition 6.10,
printed p. 65, for classical solutions of `(6.2)`–`(6.3)` on printed p. 61).

For horizon `T > 0` and smooth `ℤ^d`-periodic data `V`, `uT`, `m0` with `∫ m0 = 1`, there exists
a constant `C > 0` independent of `ε`, `F`, and the classical solution `(u, m)` such that
`∫_0^T ∫_{(0,1]^d} (|D²u|² m + F'(m) |Dm|²) dx dt ≤ C + C * ∫_{(0,1]^d} |u(0, x)| dx`. -/
theorem timeDependent_second_order_energy_bound {d : ℕ} {T : ℝ} (hT : 0 < T)
    (V uT m0 : SmoothPeriodic d)
    (hm0_mass : (∫ x in euclideanCell d, m0 x) = 1) :
    ∃ C > 0, ∀ (ε : ℝ) (F : ℝ → ℝ) (u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiffOn ℝ ∞ F (Ioi 0) →
      ContDiff ℝ ∞ (Function.uncurry u) →
      ContDiff ℝ ∞ (Function.uncurry m) →
      (∀ t ∈ Icc 0 T, IsPeriodic (u t)) →
      (∀ t ∈ Icc 0 T, IsPeriodic (m t)) →
      (∀ t ∈ Icc 0 T, ∀ x, 0 < m t x) →
      (∀ t ∈ Icc 0 T, ∀ x,
        -deriv (fun s => u s x) t -
            ε * (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
          (∑ i : Fin d, partialDeriv i (u t) x ^ 2) / 2 + V x = F (m t x)) →
      (∀ t ∈ Icc 0 T, ∀ x,
        deriv (fun s => m s x) t -
            ε * (∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) -
          (∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) = 0) →
      (∀ x, u T x = uT x) →
      (∀ x, m 0 x = m0 x) →
      ∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
          ((∑ i : Fin d, ∑ j : Fin d, partialDeriv i (partialDeriv j (u t)) x ^ 2) * m t x +
            deriv F (m t x) * (∑ i : Fin d, partialDeriv i (m t) x ^ 2)) ≤
        C + C * ∫ x in euclideanCell d, |u 0 x| := by
  sorry

end MFG.TimeDependentExistence
