/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Challenge: Conservation of Hamiltonian energy for potential mean-field games

Target from Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016),
Proposition 6.14, printed p. 67, for classical spatially periodic solutions of `(6.15)` on the unit
torus modeled via `euclideanCell d`.
-/

open MeasureTheory Set AnalysisBase.Domains
open scoped ContDiff

namespace MFG.Potential

/-- **Conservation of Hamiltonian energy** (`GPV`, Proposition 6.14, printed p. 67, for system
`(6.15)`).

For smooth `u, m` that are `ℤ^d`-periodic in space on `[0, T]` and solve `(6.15)`, the spatial
Hamiltonian energy `s ↦ ∫_{(0,1]^d} (H(x, Du) m - Φ(m) + ε Du · Dm) dx` is differentiable at every
`t ∈ [0, T]` with time derivative `0`. -/
theorem hamiltonian_energy_conservation {d : ℕ} (T ε : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hH_smooth : ContDiff ℝ ∞ (Function.uncurry H))
    (hH_per : ∀ (k : Fin d → ℤ) x p,
      H (x + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H x p)
    (hΦ_smooth : ContDiff ℝ ∞ Φ)
    (hu_smooth : ContDiff ℝ ∞ (Function.uncurry u))
    (hm_smooth : ContDiff ℝ ∞ (Function.uncurry m))
    (hu_per : ∀ t ∈ Icc 0 T, IsPeriodic (u t))
    (hm_per : ∀ t ∈ Icc 0 T, IsPeriodic (m t))
    (hhj : ∀ t ∈ Icc 0 T, ∀ x,
      -deriv (fun s => u s x) t +
          H x (WithLp.toLp 2 fun i => partialDeriv i (u t) x) =
        ε * (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) + deriv Φ (m t x))
    (hfp : ∀ t ∈ Icc 0 T, ∀ x,
      deriv (fun s => m s x) t -
          (∑ i : Fin d, partialDeriv i
            (fun y => partialDeriv i (H y)
              (WithLp.toLp 2 fun j => partialDeriv j (u t) y) * m t y) x) =
        ε * (∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x)) :
    ∀ t ∈ Icc 0 T,
      HasDerivAt
        (fun s => ∫ x in euclideanCell d,
          (H x (WithLp.toLp 2 fun i => partialDeriv i (u s) x) * m s x - Φ (m s x) +
            ε * ∑ i : Fin d, partialDeriv i (u s) x * partialDeriv i (m s) x))
        0 t := by
  sorry

end MFG.Potential
