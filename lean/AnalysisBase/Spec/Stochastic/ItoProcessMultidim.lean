/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoIntegralW

/-!
# Specification: `n`-dimensional Itô processes

Definitions only. This file is part of the trusted specification layer.

Øksendal, *Stochastic Differential Equations*, Section 4.2: for an `m`-dimensional Brownian motion
`B = (B_1, …, B_m)`, and processes `u_i`, `v_ij` (`1 ≤ i ≤ n`, `1 ≤ j ≤ m`) that each satisfy the
conditions of Definition 4.1.1, the `n` Itô processes (4.2.1)
`dX_i = u_i dt + v_i1 dB_1 + ⋯ + v_im dB_m`, or `dX = u dt + v dB` in matrix notation (4.2.2),
form an `n`-dimensional Itô process `X = (X_1, …, X_n)`.

`IsItoProcessMultidim X u v B ℱ P` says this, as `IsItoProcess` does in one dimension, with the
filtration `ℱ` in the role of the book's `H_t`. The drift is the family `u i` of real processes and
the diffusion the `n × m` matrix `v i j` of real processes, as in `itoIntegralMatrix`:

* `v i j ∈ itoClassW ℱ P 0 T` for every `i`, `j` and `T`, the book's `v_ij ∈ W_H`;
* each `u i` is jointly measurable and adapted to `ℱ`, and satisfies (4.1.5) with "for all `t`"
  inside the probability, as for `IsItoProcess`;
* each coordinate satisfies (4.2.1) in integrated form,
  `X_i(t) = X_i(0) + ∫_0^t u_i ds + ∑_j ∫_0^t v_ij dB_j`, almost surely for each `t`, with the
  integral (3.3.1) against the coordinate `B_j` (`itoIntegralW`).

The theorems assume that `B` is an `m`-dimensional Brownian motion for `ℱ`
(`IsFilteredPreBrownianMotion`).

## Main definitions

* `AnalysisBase.Stochastic.IsItoProcessMultidim`: `X` is the `n`-dimensional Itô process
  `dX = u dt + v dB` (Øksendal, Section 4.2).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **`n`-dimensional Itô process** (Øksendal, Section 4.2, (4.2.1)–(4.2.3)): `X` is the Itô
process `dX = u dt + v dB` for the `m`-dimensional `B` and the filtration `ℱ`, that is,
`X_i(t) = X_i(0) + ∫_0^t u_i(s, ω) ds + ∑_j ∫_0^t v_ij(s, ω) dB_j(s)` almost surely for each `i` and
`t`, where each `v_ij` is in the class `W(0, T)` of Definition 3.3.2 for every `T`, and each `u_i`
is jointly measurable, adapted to `ℱ`, and satisfies (4.1.5)
`P[∫_0^t |u_i(s, ω)| ds < ∞ for all t ≥ 0] = 1`. -/
structure IsItoProcessMultidim {n m : ℕ} (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (u : Fin n → ℝ≥0 → Ω → ℝ) (v : Fin n → Fin m → ℝ≥0 → Ω → ℝ)
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    Prop where
  /-- `v_ij ∈ W_H`: each `v i j` is in the class `W(0, T)` of Definition 3.3.2 for every `T`. -/
  mem_itoClassW : ∀ i j, ∀ T : ℝ≥0, v i j ∈ itoClassW ℱ P 0 T
  /-- Each drift `u_i(t, ω)` is jointly measurable. -/
  measurable_drift : ∀ i, Measurable (Function.uncurry (u i))
  /-- Each drift `u_i` is adapted to `ℱ`. -/
  adapted_drift : ∀ i, Adapted ℱ (u i)
  /-- (4.1.5) for each `u_i`: almost surely, `∫_0^t |u_i(s, ω)| ds < ∞` for all `t ≥ 0`. -/
  ae_lintegral_drift_lt_top : ∀ i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s, ‖u i s ω‖ₑ ∂(timeVolume 0 t) < ∞
  /-- (4.2.1): `X_i(t) = X_i(0) + ∫_0^t u_i ds + ∑_j ∫_0^t v_ij dB_j` almost surely, for each `i`
  and `t`. -/
  ae_eq : ∀ i, ∀ t : ℝ≥0, (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦
    X 0 ω i + ∫ s, u i s ω ∂(timeVolume 0 t) +
      ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (v i j) ω

end AnalysisBase.Stochastic
