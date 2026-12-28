/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoIntegralW

/-!
# Specification: one-dimensional Itô processes

Definitions only. This file is part of the trusted specification layer.

Øksendal, *Stochastic Differential Equations*, Definition 4.1.1: for a one-dimensional Brownian
motion `B`, an Itô process is a process `X_t` of the form (4.1.3)
`X_t = X_0 + ∫_0^t u(s, ω) ds + ∫_0^t v(s, ω) dB_s`, where `v ∈ W_H = ⋂_{T > 0} W_H(0, T)`
(Definition 3.3.2), so that (4.1.4) `P[∫_0^t v² ds < ∞ for all t ≥ 0] = 1`, and `u` is
`H_t`-adapted with (4.1.5) `P[∫_0^t |u| ds < ∞ for all t ≥ 0] = 1`.

`IsItoProcess X u v B ℱ P` says this, with the filtration `ℱ` in the role of the book's `H_t`:

* `v ∈ itoClassW ℱ P 0 T` for every `T`, which is `v ∈ W_H` (the case `T = 0` adds nothing), and
  gives (4.1.4), since `∫_0^t v² ds` increases with `t`;
* `u` is jointly measurable and adapted to `ℱ`: the book asks only that `u` be adapted, and joint
  measurability, condition (i) of Definition 3.1.4, makes each path `s ↦ u(s, ω)` measurable, so
  that `∫_0^t u ds` is a Lebesgue integral;
* (4.1.5), with "for all `t`" inside the probability, as a lower Lebesgue integral of `‖u‖ₑ`, so
  that off a null set the Bochner integral `∫_0^t u ds` in (4.1.3) takes no junk value;
* (4.1.3) almost surely for each `t`, with the integral (3.3.1) (`itoIntegralW`), which is defined
  up to a null set for each interval `[0, t]`.

As for `itoIntegral` and `itoIntegralW`, the theorems assume that `B` is a Brownian motion for `ℱ`
(`IsFilteredPreBrownianReal`).

## Main definitions

* `AnalysisBase.Stochastic.IsItoProcess`: `X` is the Itô process `dX_t = u dt + v dB_t`
  (Definition 4.1.1).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **One-dimensional Itô process** (Øksendal, Definition 4.1.1): `X` is the Itô process
`dX_t = u dt + v dB_t` for `B` and the filtration `ℱ`, that is (4.1.3)
`X_t = X_0 + ∫_0^t u(s, ω) ds + ∫_0^t v(s, ω) dB_s` almost surely for each `t`, where `v` is in
the class `W(0, T)` of Definition 3.3.2 for every `T` (so (4.1.4) holds), and `u` is jointly
measurable, adapted to `ℱ`, and satisfies (4.1.5) `P[∫_0^t |u(s, ω)| ds < ∞ for all t ≥ 0] = 1`. -/
structure IsItoProcess (X u v B : ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    Prop where
  /-- `v ∈ W_H`: `v` is in the class `W(0, T)` of Definition 3.3.2 for every `T`. -/
  mem_itoClassW : ∀ T : ℝ≥0, v ∈ itoClassW ℱ P 0 T
  /-- The drift `u(t, ω)` is jointly measurable. -/
  measurable_drift : Measurable (Function.uncurry u)
  /-- The drift `u` is adapted to `ℱ`. -/
  adapted_drift : Adapted ℱ u
  /-- (4.1.5): almost surely, `∫_0^t |u(s, ω)| ds < ∞` for all `t ≥ 0`. -/
  ae_lintegral_drift_lt_top : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s, ‖u s ω‖ₑ ∂(timeVolume 0 t) < ∞
  /-- (4.1.3): `X_t = X_0 + ∫_0^t u ds + ∫_0^t v dB` almost surely, for each `t`. -/
  ae_eq : ∀ t : ℝ≥0, X t =ᵐ[P] fun ω ↦
    X 0 ω + ∫ s, u s ω ∂(timeVolume 0 t) + itoIntegralW B ℱ P 0 t v ω

end AnalysisBase.Stochastic
