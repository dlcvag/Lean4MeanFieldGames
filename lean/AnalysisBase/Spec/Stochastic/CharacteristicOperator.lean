/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FirstExitTime

/-! # The characteristic operator of a process

Øksendal, *Stochastic Differential Equations*, Definitions 7.5.1 and 7.5.2. For a process `X`
started at `x` and an open set `U ∋ x`, let `τ_U = inf {t > 0 ; X_t ∉ U}`. The characteristic
operator is the limit of `(E[f(X_{τ_U})] - f(x)) / E[τ_U]` as the open sets `U` shrink to `x`. -/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace AnalysisBase.Stochastic

/-- **Characteristic operator** (Øksendal, Definition 7.5.1): let `X` be a process started at `x`.
`HasCharacteristicOperatorAt X P f x a` says that the characteristic operator `𝒜` of `X` is defined
for `f` at `x`, with `𝒜 f(x) = a`. The limit is over the open sets `U ∋ x` that shrink to `x`: the
quotient is as close to `a` as one likes for every open `U ∋ x` inside some neighbourhood of `x`.
It asks that `E[τ_U] > 0` for every open `U ∋ x`, so that the quotient is never Lean's `0 / 0`: the
book's diffusions have continuous paths, which stay in `U` for some positive time, and a process
that leaves every `U ∋ x` at once has no characteristic operator at `x`. Where some `E[τ_U]` is
finite, it also asks that `τ_U < ∞` almost surely for all small `U`, as for the book's diffusions:
a finite lower integral alone does not give this when `τ_U` is not measurable, and `E[f(X_{τ_U})]`
would then depend on the arbitrary value `untopA` takes at `∞`. The set of the `f` with
`𝒜 f(x) = a` for some `a`, at every `x`, is the book's `D_𝒜`. -/
structure HasCharacteristicOperatorAt {Ω E : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace E]
    (X : ℝ≥0 → Ω → E) (P : Measure Ω) (f : E → ℝ) (x : E) (a : ℝ) : Prop where
  /-- `E[τ_U] > 0` for every open `U ∋ x`, so the quotient below is never `0 / 0`. -/
  lintegral_firstExitTime_pos : ∀ U, IsOpen U → x ∈ U →
    0 < ∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P
  /-- If `E[τ_U] < ∞` for some open `U ∋ x`, then `τ_U < ∞` almost surely for all small ones, so
  the value that `untopA` gives at `∞` never matters below. -/
  ae_firstExitTime_ne_top :
    (∃ U, IsOpen U ∧ x ∈ U ∧ ∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P < ∞) →
      ∀ᶠ U in (𝓝 x).smallSets ⊓ 𝓟 {U | IsOpen U ∧ x ∈ U},
        ∀ᵐ ω ∂P, firstExitTime U 0 (fun t ↦ X t ω) ≠ ⊤
  /-- If `E[τ_U] < ∞` for some open `U ∋ x`, then `E[f(X_{τ_U})]` exists for all small ones. -/
  eventually_integrable :
    (∃ U, IsOpen U ∧ x ∈ U ∧ ∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P < ∞) →
      ∀ᶠ U in (𝓝 x).smallSets ⊓ 𝓟 {U | IsOpen U ∧ x ∈ U},
        Integrable (fun ω ↦ f (X (firstExitTime U 0 fun t ↦ X t ω).untopA ω)) P
  /-- (7.5.1): if `E[τ_U] < ∞` for some open `U ∋ x`, then
  `(E[f(X_{τ_U})] - f(x)) / E[τ_U] → a` as `U ↓ x`. -/
  tendsto :
    (∃ U, IsOpen U ∧ x ∈ U ∧ ∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P < ∞) →
      Tendsto (fun U ↦ (∫ ω, f (X (firstExitTime U 0 fun t ↦ X t ω).untopA ω) ∂P - f x) /
          (∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P).toReal)
        ((𝓝 x).smallSets ⊓ 𝓟 {U | IsOpen U ∧ x ∈ U}) (𝓝 a)
  /-- If `E[τ_U] = ∞` for every open `U ∋ x`, then `𝒜 f(x) = 0` by definition. -/
  eq_zero : (∀ U, IsOpen U → x ∈ U →
    ∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P = ∞) → a = 0

/-- **Trap** (Øksendal, Definition 7.5.2): the point `x` is a trap for the process `X` started at
`x` if almost surely `X_t = x` for every `t`. -/
def IsTrap {Ω E : Type*} {mΩ : MeasurableSpace Ω} (X : ℝ≥0 → Ω → E) (P : Measure Ω) (x : E) :
    Prop :=
  ∀ᵐ ω ∂P, ∀ t, X t ω = x

end AnalysisBase.Stochastic
