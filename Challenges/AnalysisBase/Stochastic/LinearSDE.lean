/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Spec.Stochastic.ItoProcessMultidim

/-!
# Challenge: the linear equation of the electric circuit (Øksendal, Example 5.1.3)

Target statements for Øksendal, *Stochastic Differential Equations*, Example 5.1.3: the charge
`Q_t` of an electric circuit driven by a noisy force, `L Q'' + R Q' + Q / C = G_t + α W_t`, becomes
for `X = (Q, Q')` the two-dimensional linear equation (5.1.9)
`dX = A X dt + H(t) dt + K dB_t`, with a one-dimensional Brownian motion `B`. Multiplying by
`exp(-At)` and applying the general Itô formula (Theorem 4.2.1) to `g(t, x) = exp(-At) x` gives
`exp(-At) X(t) - X(0) = ∫_0^t exp(-As) H(s) ds + ∫_0^t exp(-As) K dB_s`, and integration by parts
(Theorem 4.1.5) gives (5.1.12),
`X(t) = exp(At) [X(0) + exp(-At) K B_t + ∫_0^t exp(-As) [H(s) + A K B_s] ds]`.

* The book's `A`, `H` and `K` are those of the circuit (5.1.10). The targets are stated for any
  dimension `n`, any matrix `A`, any deterministic `H` and any constant vector `K`, since the
  derivation doesn't use their form.
* `B` is a one-dimensional Brownian motion for `ℱ` (`IsFilteredPreBrownianMotion` with `m = 1`),
  jointly measurable, with almost every path continuous, and `X` is an `n`-dimensional Itô process
  `dX = (A X + H) dt + K dB` (`IsItoProcessMultidim`), jointly measurable, adapted, with almost
  every path continuous, as in the general Itô formula (`ItoFormulaMultidim`).
* Matrix products are written as sums over coordinates, and `exp` is Mathlib's exponential of a
  square matrix (`NormedSpace.exp`). Both conclusions hold almost surely, for each `t` and each
  coordinate `i`.

* `AnalysisBase.Stochastic.linear_sde_exp_neg_ae_eq`
* `AnalysisBase.Stochastic.linear_sde_ae_eq`
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The linear equation, multiplied by `exp(-At)`** (Øksendal, Example 5.1.3, the identity
before (5.1.12)): let `B` be a one-dimensional Brownian motion for `ℱ`, jointly measurable and with
almost every path continuous, and let `X` solve `dX = A X dt + H(t) dt + K dB_t`, jointly
measurable, adapted, with almost every path continuous. Then for each `t`, almost surely,
`exp(-At) X(t) - X(0) = ∫_0^t exp(-As) H(s) ds + ∫_0^t exp(-As) K dB_s`. -/
theorem linear_sde_exp_neg_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (A : Matrix (Fin n) (Fin n) ℝ)
    (H : ℝ≥0 → Fin n → ℝ) (K : Fin n → ℝ) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoProcessMultidim X (fun i t ω ↦ ∑ j, A i j * X t ω j + H t i)
      (fun i _ _ _ ↦ K i) B ℱ P)
    (hXm : Measurable (Function.uncurry X)) (hXa : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (t : ℝ≥0) (i : Fin n) :
    (fun ω ↦ ∑ j, NormedSpace.exp (-(t : ℝ) • A) i j * X t ω j - X 0 ω i) =ᵐ[P] fun ω ↦
      ∫ s, ∑ j, NormedSpace.exp (-(s : ℝ) • A) i j * H s j ∂(timeVolume 0 t) +
        itoIntegralW (fun s ω ↦ B s ω 0) ℱ P 0 t
          (fun s _ ↦ ∑ j, NormedSpace.exp (-(s : ℝ) • A) i j * K j) ω := by
  sorry

/-- **The solution of the linear equation** (Øksendal, Example 5.1.3, (5.1.12)): let `B` be a
one-dimensional Brownian motion for `ℱ`, jointly measurable and with almost every path continuous,
and let `X` solve `dX = A X dt + H(t) dt + K dB_t`, jointly measurable, adapted, with almost every
path continuous. Then for each `t`, almost surely,
`X(t) = exp(At) [X(0) + exp(-At) K B_t + ∫_0^t exp(-As) [H(s) + A K B_s] ds]`. -/
theorem linear_sde_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (A : Matrix (Fin n) (Fin n) ℝ)
    (H : ℝ≥0 → Fin n → ℝ) (K : Fin n → ℝ) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoProcessMultidim X (fun i t ω ↦ ∑ j, A i j * X t ω j + H t i)
      (fun i _ _ _ ↦ K i) B ℱ P)
    (hXm : Measurable (Function.uncurry X)) (hXa : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (t : ℝ≥0) (i : Fin n) :
    (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦ ∑ j, NormedSpace.exp ((t : ℝ) • A) i j *
      (X 0 ω j + (∑ k, NormedSpace.exp (-(t : ℝ) • A) j k * K k) * B t ω 0 +
        ∫ s, ∑ k, NormedSpace.exp (-(s : ℝ) • A) j k *
          (H s k + (∑ l, A k l * K l) * B s ω 0) ∂(timeVolume 0 t)) := by
  sorry

end AnalysisBase.Stochastic
