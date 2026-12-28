/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Challenge: First-order energy estimates for time-dependent mean-field games

Targets for the value-function lower bound (`GPV`, Proposition 6.2, p. 62) and the time-dependent
first-order Lasry–Lions energy estimate (`GPV`, Proposition 6.6, p. 63) for classical solutions of
the quadratic-Hamiltonian mean-field game system on the torus.
-/

open AnalysisBase.Domains MeasureTheory Set Filter
open scoped ContDiff BigOperators Topology

namespace MFG.TimeDependentExistence

/-- Lower bound on the value function for the time-dependent mean-field game (`GPV`,
Proposition 6.2, p. 62). -/
theorem valueFunction_lower_bound {d : ℕ}
    (u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (V uT : SmoothPeriodic d)
    (F : ℝ → ℝ) (ε T : ℝ) (hε : 0 ≤ ε)
    (hu_smooth : ContDiff ℝ ∞ (Function.uncurry u))
    (hu_per : ∀ t ∈ Set.Icc 0 T, IsPeriodic (u t))
    (hm_pos : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 < m t x)
    (hF_nonneg : ∀ s > 0, 0 ≤ F s)
    (hu_term : ∀ x, u T x = uT x)
    (hHJ : ∀ t ∈ Set.Icc 0 T, ∀ x,
      -deriv (fun s => u s x) t -
        ε * (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
        (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) / 2 + V x = F (m t x))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) :
    -sSup (Set.range fun y => |uT y|) -
      (T - t) * sSup (Set.range fun y => |V y|) ≤ u t x := by
  sorry

/-- Time-dependent first-order Lasry–Lions energy estimate (`GPV`, Proposition 6.6, p. 63). -/
theorem timeDependent_first_order_energy_bound {d : ℕ}
    (V uT m0 : SmoothPeriodic d) (F : ℝ → ℝ) (CF ε T : ℝ)
    (hε : 0 ≤ ε) (hT : 0 < T)
    (hm0_pos : ∀ x, 0 < m0 x)
    (hm0_mass : (∫ x in euclideanCell d, m0 x) = 1)
    (hF_cont : ContinuousOn F (Set.Ioi 0))
    (hF_cond : ∀ ρ : SmoothPeriodic d, (∀ x, 0 < ρ x) →
      (∫ x in euclideanCell d, ρ x) = 1 →
      (∫ x in euclideanCell d, F (ρ x)) ≤
        CF + (1 / 2 : ℝ) * ∫ x in euclideanCell d, ρ x * F (ρ x)) :
    ∃ C > 0, ∀ (u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ ∞ (Function.uncurry u) →
      ContDiff ℝ ∞ (Function.uncurry m) →
      (∀ t ∈ Set.Icc 0 T, IsPeriodic (u t)) →
      (∀ t ∈ Set.Icc 0 T, IsPeriodic (m t)) →
      (∀ t ∈ Set.Icc 0 T, ∀ x, 0 < m t x) →
      (∀ x, u T x = uT x) →
      (∀ x, m 0 x = m0 x) →
      (∀ t ∈ Set.Icc 0 T, ∀ x,
        -deriv (fun s => u s x) t -
          ε * (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
          (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) / 2 + V x = F (m t x)) →
      (∀ t ∈ Set.Icc 0 T, ∀ x,
        deriv (fun s => m s x) t -
          ε * (∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) -
          (∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) = 0) →
      (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
        ((m t x + m0 x) * ((∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) / 2) +
          m t x * F (m t x))) ≤ C := by
  sorry

end MFG.TimeDependentExistence
