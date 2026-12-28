/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Hyperbolic.Wave

/-!
# Challenge: Uniqueness and finite propagation speed for the one-dimensional wave equation

Targets from `PDEBase.Hyperbolic.WaveEnergy`: uniqueness on an interval and finite speed of
propagation, by the energy method (Evans, §2.4.3).
-/

open Set MeasureTheory

open scoped Interval Topology

namespace PDEBase.Hyperbolic

/-- **Evans §2.4.3, Theorem 5, p. 82 (proof p. 83)**, in one space dimension.
The book treats bounded smooth domains in `n` dimensions; here the domain is `(a,b)`.
Two `C²` functions on the closed cylinder with equal wave operators, boundary values,
initial displacements and initial velocities agree on the cylinder. Equality of the wave
operators expresses a common, arbitrary forcing term. `ContDiffOn` and derivatives within
the closed cylinder express regularity up to the boundary without assumptions outside it.
The proof applies the integral energy method to their difference. -/
theorem wave_unique_interval {u v : ℝ × ℝ → ℝ} {a b T : ℝ}
    (hab : a < b) (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 u (Icc a b ×ˢ Icc 0 T))
    (hv : ContDiffOn ℝ 2 v (Icc a b ×ˢ Icc 0 T))
    (hforcing : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc 0 T,
      waveDt (waveDt u (Icc a b ×ˢ Icc 0 T)) (Icc a b ×ˢ Icc 0 T) (x, t) -
        waveDx (waveDx u (Icc a b ×ˢ Icc 0 T)) (Icc a b ×ˢ Icc 0 T) (x, t) =
      waveDt (waveDt v (Icc a b ×ˢ Icc 0 T)) (Icc a b ×ˢ Icc 0 T) (x, t) -
        waveDx (waveDx v (Icc a b ×ˢ Icc 0 T)) (Icc a b ×ˢ Icc 0 T) (x, t))
    (hboundary : ∀ t ∈ Icc 0 T, u (a, t) = v (a, t) ∧ u (b, t) = v (b, t))
    (hinitial : ∀ x ∈ Icc a b, u (x, 0) = v (x, 0))
    (hvelocity : ∀ x ∈ Ioo a b,
      waveDt u (Icc a b ×ˢ Icc 0 T) (x, 0) =
        waveDt v (Icc a b ×ˢ Icc 0 T) (x, 0)) :
    EqOn u v (Icc a b ×ˢ Icc 0 T) := by
  sorry

/-- **Evans §2.4.3, Theorem 6, p. 84** (cone defined on p. 83), in one space dimension.
The book states this in `n` dimensions. A `C²` solution of `u_tt = u_xx` on the
nonnegative-time half-space, whose initial displacement and velocity vanish on the open
ball `(x₀-t₀,x₀+t₀)`, vanishes on the entire closed backwards cone, including its apex.
`ContDiffOn` expresses regularity up to initial time; no regularity at negative times is
assumed. In one dimension we prove the same domain-of-dependence conclusion by the two
characteristic quantities `u_t + u_x` and `u_t - u_x`. -/
theorem wave_finite_propagation {u : ℝ × ℝ → ℝ} {x₀ t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (hu : ContDiffOn ℝ 2 u ((univ : Set ℝ) ×ˢ Ici 0))
    (hpde : ∀ x t : ℝ, 0 < t →
      waveDt (waveDt u ((univ : Set ℝ) ×ˢ Ici 0)) ((univ : Set ℝ) ×ˢ Ici 0) (x, t) =
      waveDx (waveDx u ((univ : Set ℝ) ×ˢ Ici 0)) ((univ : Set ℝ) ×ˢ Ici 0) (x, t))
    (hinitial : ∀ x ∈ Ioo (x₀ - t₀) (x₀ + t₀), u (x, 0) = 0)
    (hvelocity : ∀ x ∈ Ioo (x₀ - t₀) (x₀ + t₀),
      waveDt u ((univ : Set ℝ) ×ˢ Ici 0) (x, 0) = 0) :
    ∀ x t : ℝ, t ∈ Icc 0 t₀ → |x - x₀| ≤ t₀ - t → u (x, t) = 0 := by
  sorry

end PDEBase.Hyperbolic
