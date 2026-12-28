/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Hyperbolic.Wave

/-!
# Challenge: One-dimensional nonhomogeneous wave equation via Duhamel's formula

Targets from `PDEBase.Hyperbolic.WaveDuhamel`: integrability, regularity, the equation and the
initial conditions for Duhamel's formula (Evans, §2.4.2).
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace PDEBase.Hyperbolic

/-- Explicit interval integrability of both the inner spatial integral and the outer time integral
in `PDEBase.Hyperbolic.waveDuhamel` for `t ≥ 0` (L. C. Evans, *Partial Differential Equations*,
2nd ed., §2.4.2, formula (41) and Example (i), p. 81), certifying that neither integral is
vacuous. -/
theorem waveDuhamel_intervalIntegrable {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0))
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∀ s ∈ Icc 0 t,
        IntervalIntegrable (fun y => f y s) volume (x - (t - s)) (x + (t - s))) ∧
      IntervalIntegrable (fun s => ∫ y in (x - (t - s))..(x + (t - s)), f y s) volume 0 t := by
  sorry

/-- **Evans §2.4.2, Theorem 4 (i) (p. 81), for `n = 1`.** For `f ∈ C¹(ℝ × [0, ∞))`, Duhamel's
formula defines `u ∈ C²(ℝ × [0, ∞))`.

Evans states Theorem 4 in `n` space dimensions (with `n ≥ 2` in the theorem header and regularity
`f ∈ C^{⌊n/2⌋ + 1}(ℝⁿ × [0, ∞))`), and derives the `n = 1` formula in Example (i) (p. 81); for
`n = 1`, `⌊n/2⌋ + 1 = 1`. -/
theorem waveDuhamel_contDiffOn {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0)) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => waveDuhamel f p.1 p.2) (univ ×ˢ Ici 0) := by
  sorry

/-- **Evans §2.4.2, Theorem 4 (ii) (p. 81), for `n = 1`.** For `f ∈ C¹(ℝ × [0, ∞))`, Duhamel's
formula solves the nonhomogeneous wave equation `u_tt - u_xx = f` on `ℝ × (0, ∞)`.

Evans states Theorem 4 in `n` space dimensions (`u_tt - Δu = f` in `ℝⁿ × (0, ∞)`); for `n = 1`,
`Δu = u_xx` and `⌊n/2⌋ + 1 = 1` (Example (i), p. 81). -/
theorem waveDuhamel_wave {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0))
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun s => deriv (fun r => waveDuhamel f x r) s) t -
      deriv (fun y => deriv (fun z => waveDuhamel f z t) y) x = f x t := by
  sorry

/-- **Evans §2.4.2, Theorem 4 (iii), first limit (p. 81), for `n = 1`.** Duhamel's formula
satisfies `u(x⁰, 0) = 0` and `u(x, t) → 0` as `(x, t) → (x⁰, 0)`, `t > 0`.

Evans states Theorem 4 in `n` space dimensions; this is the `n = 1` specialization (Example (i),
p. 81). -/
theorem waveDuhamel_tendsto {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0))
    (x₀ : ℝ) :
    waveDuhamel f x₀ 0 = 0 ∧
      Tendsto (fun p : ℝ × ℝ => waveDuhamel f p.1 p.2)
        (𝓝[{p : ℝ × ℝ | 0 < p.2}] (x₀, 0)) (𝓝 0) := by
  sorry

/-- **Evans §2.4.2, Theorem 4 (iii), second limit (p. 81), for `n = 1`.** The right-hand time
derivative of `u(x⁰, ·)` at `t = 0` is `0`, and `u_t(x, t) → 0` as `(x, t) → (x⁰, 0)`, `t > 0`.

Evans states Theorem 4 in `n` space dimensions; this is the `n = 1` specialization (Example (i),
p. 81). -/
theorem waveDuhamel_tendsto_deriv {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0))
    (x₀ : ℝ) :
    HasDerivWithinAt (fun r => waveDuhamel f x₀ r) 0 (Ici 0) 0 ∧
      Tendsto (fun p : ℝ × ℝ => deriv (fun r => waveDuhamel f p.1 r) p.2)
        (𝓝[{p : ℝ × ℝ | 0 < p.2}] (x₀, 0)) (𝓝 0) := by
  sorry

end PDEBase.Hyperbolic
