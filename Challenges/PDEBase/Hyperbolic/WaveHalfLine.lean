/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Hyperbolic.Wave

/-!
# Challenge: The wave equation on the half-line by reflection

Targets from `PDEBase.Hyperbolic.WaveHalfLine`: integrability, regularity, the equation, the
boundary condition and the initial conditions for the reflection formula (Evans, §2.4.1).
-/

open Set Filter Topology intervalIntegral

noncomputable section

namespace PDEBase.Hyperbolic

/-- Explicit interval integrability of `h` on both integration intervals occurring in
`PDEBase.Hyperbolic.waveHalfLine` (L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.4.1,
formula (10), p. 69), ensuring the integrals in `waveHalfLine` are non-vacuous for `x, t ≥ 0`. -/
theorem waveHalfLine_intervalIntegrable {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 0))
    {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    (t ≤ x → IntervalIntegrable h MeasureTheory.volume (x - t) (x + t)) ∧
      (x < t → IntervalIntegrable h MeasureTheory.volume (t - x) (x + t)) := by
  sorry

/-- **Evans §2.4.1, "A reflection method" (p. 69), regularity.** Under `g ∈ C²([0, ∞))`,
`h ∈ C¹([0, ∞))`, and the compatibility conditions `g(0) = 0`, `h(0) = 0`, `g''(0⁺) = 0`, the
half-line reflection formula satisfies `u ∈ C²([0, ∞) × [0, ∞))`.

Evans remarks on p. 69 that `u` does not belong to `C²` up to the characteristic `x = t` unless
`g''(0) = 0`; on `[0, ∞)` the right-hand second derivative at `0` is written with iterated
`derivWithin ... (Ici 0)`. -/
theorem waveHalfLine_contDiffOn {g h : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ici 0)) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hg''0 : derivWithin (derivWithin g (Ici 0)) (Ici 0) 0 = 0) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => waveHalfLine g h p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
  sorry

/-- **Evans §2.4.1, "A reflection method", formula (9)₁ (p. 69).** Under the compatibility
conditions at `x = 0`, `u` solves `u_tt = u_xx` at every point `(x, t)` of the open quadrant
`(0, ∞) × (0, ∞)`. -/
theorem waveHalfLine_wave {g h : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ici 0)) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hg''0 : derivWithin (derivWithin g (Ici 0)) (Ici 0) 0 = 0)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    deriv (fun s => deriv (fun r => waveHalfLine g h x r) s) t =
      deriv (fun y => deriv (fun z => waveHalfLine g h z t) y) x := by
  sorry

/-- **Evans §2.4.1, "A reflection method", formula (9)₃ (p. 69).** Homogeneous Dirichlet boundary
condition on `{x = 0} × [0, ∞)`: `u(0, t⁰) = 0` and `u(x, t) → 0` as `(x, t) → (0, t⁰)` within
`(0, ∞) × (0, ∞)`. -/
theorem waveHalfLine_boundary {g h : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ici 0)) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hg''0 : derivWithin (derivWithin g (Ici 0)) (Ici 0) 0 = 0)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    waveHalfLine g h 0 t₀ = 0 ∧
      Tendsto (fun p : ℝ × ℝ => waveHalfLine g h p.1 p.2)
        (𝓝[{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}] (0, t₀)) (𝓝 0) := by
  sorry

/-- **Evans §2.4.1, "A reflection method", formula (9)₂, first initial condition (p. 69).**
`u(x⁰, 0) = g(x⁰)` and `u(x, t) → g(x⁰)` as `(x, t) → (x⁰, 0)` within `(0, ∞) × (0, ∞)`. -/
theorem waveHalfLine_tendsto {g h : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ici 0)) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hg''0 : derivWithin (derivWithin g (Ici 0)) (Ici 0) 0 = 0)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    waveHalfLine g h x₀ 0 = g x₀ ∧
      Tendsto (fun p : ℝ × ℝ => waveHalfLine g h p.1 p.2)
        (𝓝[{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}] (x₀, 0)) (𝓝 (g x₀)) := by
  sorry

/-- **Evans §2.4.1, "A reflection method", formula (9)₂, second initial condition (p. 69).**
The right-hand time derivative of `u(x⁰, ·)` at `t = 0` is `h(x⁰)`, and `u_t(x, t) → h(x⁰)` as
`(x, t) → (x⁰, 0)` within `(0, ∞) × (0, ∞)`. -/
theorem waveHalfLine_tendsto_deriv {g h : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ici 0)) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hg''0 : derivWithin (derivWithin g (Ici 0)) (Ici 0) 0 = 0)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    HasDerivWithinAt (fun r => waveHalfLine g h x₀ r) (h x₀) (Ici 0) 0 ∧
      Tendsto (fun p : ℝ × ℝ => deriv (fun r => waveHalfLine g h p.1 r) p.2)
        (𝓝[{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}] (x₀, 0)) (𝓝 (h x₀)) := by
  sorry

end PDEBase.Hyperbolic
