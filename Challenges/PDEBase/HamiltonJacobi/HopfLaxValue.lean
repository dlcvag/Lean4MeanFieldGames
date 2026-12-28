/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.HopfLax

/-!
# Challenge: The Hopf–Lax formula: attainment and the optimal-control value

Targets for `PDEBase.HamiltonJacobi.HopfLaxValue` (Evans, §3.3.2, Theorem 4): for a convex
superlinear Lagrangian and a Lipschitz initial datum, the infimum in the Hopf–Lax formula is
attained, and equals the least augmented action over `C¹` curves.
-/

namespace PDEBase.HamiltonJacobi

open Set Filter Topology Metric MeasureTheory

/-- **Evans §3.3.2, Theorem 4, eq. (21) and Step 3 (pp. 123–124): attainment in the Hopf–Lax
formula.** For a convex superlinear Lagrangian `L : ℝⁿ → ℝ`, a `K`-Lipschitz initial datum
`g : ℝⁿ → ℝ`, `x ∈ ℝⁿ`, and `t > 0`, `hopfLax L g x t` is the least element of
`{ t L((x - y)/t) + g(y) | y ∈ ℝⁿ }`; in particular, the infimum defining `hopfLax` is attained at
some `y ∈ ℝⁿ`. -/
theorem hopfLax_isLeast {n : ℕ}
    {L g : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal}
    (hL : ConvexOn ℝ Set.univ L) (hs : Superlinear L) (hg : LipschitzWith K g)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    IsLeast (Set.range fun y => t * L (t⁻¹ • (x - y)) + g y) (hopfLax L g x t) := by
  sorry

/-- **Evans §3.3.2, Theorem 4 (pp. 123–124): the Hopf–Lax formula is the value function.**
For a convex superlinear Lagrangian `L : ℝⁿ → ℝ`, a `K`-Lipschitz initial datum `g : ℝⁿ → ℝ`,
`x ∈ ℝⁿ`, and `t > 0`:
1. for every curve `w ∈ C¹([0, t]; ℝⁿ)`, the running cost `s ↦ L(derivWithin w [0, t] s)` is
   interval-integrable on `0..t`;
2. `hopfLax L g x t` is the least element (`IsLeast`) of the set of augmented action values
   `∫₀ᵗ L(w'(s)) ds + g(w(0))` over curves `w ∈ C¹([0, t]; ℝⁿ)` satisfying `w(t) = x`; and
3. the infimum (`sInf`) of those augmented action values equals `hopfLax L g x t`.

Compared with Evans's eqs. (17) and (21), curves in `C¹([0, t]; ℝⁿ)` are represented by
`ContDiffOn ℝ 1 w (Set.Icc 0 t)` with within-derivative `derivWithin w (Set.Icc 0 t) s` (which
depends only on `w` on `[0, t]` and agrees with `deriv w s` on `(0, t)`), and integrability and
`IsLeast` are stated explicitly alongside `sInf` so that neither the interval integral nor the
conditional real infimum can take a junk value. -/
theorem hopfLax_value_function {n : ℕ}
    {L g : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal}
    (hL : ConvexOn ℝ Set.univ L) (hs : Superlinear L) (hg : LipschitzWith K g)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    (∀ w : ℝ → EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 w (Set.Icc 0 t) →
      IntervalIntegrable (fun s => L (derivWithin w (Set.Icc 0 t) s))
        MeasureTheory.volume 0 t) ∧
    IsLeast
      { J : ℝ | ∃ w : ℝ → EuclideanSpace ℝ (Fin n),
        ContDiffOn ℝ 1 w (Set.Icc 0 t) ∧ w t = x ∧
          J = (∫ s in (0 : ℝ)..t, L (derivWithin w (Set.Icc 0 t) s)) + g (w 0) }
      (hopfLax L g x t) ∧
    sInf
      { J : ℝ | ∃ w : ℝ → EuclideanSpace ℝ (Fin n),
        ContDiffOn ℝ 1 w (Set.Icc 0 t) ∧ w t = x ∧
          J = (∫ s in (0 : ℝ)..t, L (derivWithin w (Set.Icc 0 t) s)) + g (w 0) } =
      hopfLax L g x t := by
  sorry

end PDEBase.HamiltonJacobi
