/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Spec.Stochastic.Generator
import AnalysisBase.Spec.Stochastic.ItoDiffusion
import AnalysisBase.Spec.Stochastic.ItoProcessMultidim

/-!
# Challenge: the generator of an Itô diffusion (Øksendal, 7.3)

Target statements for Øksendal, *Stochastic Differential Equations*, Section 7.3: Definition 7.3.1,
Lemma 7.3.2, Theorem 7.3.3 and Examples 7.3.4 and 7.3.5.

* `HasGeneratorAt.unique`: the generator at a point is well defined (Definition 7.3.1).
* `integral_comp_stoppedValue_eq_of_isItoProcessMultidim`: Lemma 7.3.2, the expectation of `f(Y_τ)`
  for an Itô process `Y` started at `x`, `f ∈ C²` with compact support and a stopping time `τ` with
  `E[τ] < ∞`. The integral over `[0, τ]` is the integral against `timeVolume 0 (τ ω).untopA`, where
  `untopA` reads the finite value of `τ` as a number.
* `hasGeneratorAt_of_isItoDiffusion`: Theorem 7.3.3, `A f = L f` for `f ∈ C²` with compact support.
* `isItoDiffusion_add_brownian`, `hasGeneratorAt_add_brownian`: Example 7.3.4, the `n`-dimensional
  Brownian motion started at `x` is the diffusion `dX = dB`, and its generator is `½ Δ`.
* `isItoDiffusion_graph_brownian`, `hasGeneratorAt_graph_brownian`: Example 7.3.5, the graph
  `(t_0 + t, x_0 + B_t)` of a one-dimensional Brownian motion is a diffusion, and its generator is
  the heat operator `∂f/∂t + ½ ∂²f/∂x²`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Laplacian

namespace AnalysisBase.Stochastic

/-- **The generator at a point is well defined** (Øksendal, Definition 7.3.1): there is at most one
`a` with `A f(x) = a`. -/
theorem HasGeneratorAt.unique {Ω E : Type*} {mΩ : MeasurableSpace Ω} {X : ℝ≥0 → Ω → E}
    {P : Measure Ω} {f : E → ℝ} {x : E} {a a' : ℝ} (h : HasGeneratorAt X P f x a)
    (h' : HasGeneratorAt X P f x a') : a = a' := by
  sorry

/-- **The expectation of a function of a stopped Itô process** (Øksendal, Lemma 7.3.2): let `Y` be
the `n`-dimensional Itô process `Y_t = x + ∫_0^t u ds + ∫_0^t v dB`, let `f` be a `C²` function with
compact support, let `τ` be a stopping time with `E[τ] < ∞`, and let `u(t, ω)` and `v(t, ω)` be
bounded on the set of `(t, ω)` with `Y_t(ω)` in the support of `f`. Then
`E[f(Y_τ)] = f(x) + E[∫_0^τ (∑_i u_i ∂_i f(Y_s) + ½ ∑_{i,j} (v vᵀ)_{ij} ∂_ij f(Y_s)) ds]`. -/
theorem integral_comp_stoppedValue_eq_of_isItoProcessMultidim {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n m : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : Fin n → ℝ≥0 → Ω → ℝ}
    {v : Fin n → Fin m → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (hY : IsItoProcessMultidim Y u v B ℱ P)
    (hYm : Measurable (Function.uncurry Y)) (hYa : Adapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) {x : EuclideanSpace ℝ (Fin n)}
    (hY0 : ∀ᵐ ω ∂P, Y 0 ω = x) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f)
    (hb : ∃ C, ∀ t ω, Y t ω ∈ tsupport f → (∀ i, |u i t ω| ≤ C) ∧ ∀ i l, |v i l t ω| ≤ C)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτi : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞) :
    ∫ ω, f (stoppedValue Y τ ω) ∂P = f x + ∫ ω, ∫ s,
      (∑ i, u i s ω * fderiv ℝ f (Y s ω) (EuclideanSpace.single i 1) +
        (∑ i, ∑ j, (∑ l, v i l s ω * v j l s ω) *
          fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) (Y s ω)
            (EuclideanSpace.single j 1)) / 2) ∂(timeVolume 0 (τ ω).untopA) ∂P := by
  sorry

/-- **The generator of an Itô diffusion** (Øksendal, Theorem 7.3.3): let `X` be the Itô diffusion
`dX_t = b(X_t) dt + σ(X_t) dB_t` started at `x`, and let `f` be a `C²` function with compact
support. Then `f ∈ D_A(x)` and
`A f(x) = ∑_i b_i(x) ∂_i f(x) + ½ ∑_{i,j} (σ σᵀ)_{ij}(x) ∂_ij f(x)` (7.3.3). -/
theorem hasGeneratorAt_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    HasGeneratorAt X P f x (diffusionOperator b σ f x) := by
  sorry

/-- **Brownian motion is the diffusion `dX = dB`** (Øksendal, Example 7.3.4): the Brownian motion
`x + B_t` started at `x` is the Itô diffusion with `b = 0` and `σ` the identity matrix. -/
theorem isItoDiffusion_add_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (x : EuclideanSpace ℝ (Fin n)) :
    IsItoDiffusion (fun t ω ↦ x + B t ω) (fun _ ↦ 0) (fun _ i j ↦ if i = j then 1 else 0) 0 x
      B ℱ P := by
  sorry

/-- **The generator of Brownian motion is `½ Δ`** (Øksendal, Example 7.3.4): for a `C²` function `f`
with compact support, `A f = ½ ∑_i ∂²f/∂x_i²` for the Brownian motion `x + B_t` started at `x`. -/
theorem hasGeneratorAt_add_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (x : EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    HasGeneratorAt (fun t ω ↦ x + B t ω) P f x (Δ f x / 2) := by
  sorry

/-- **The graph of Brownian motion is a diffusion** (Øksendal, Example 7.3.5): for a one-dimensional
Brownian motion `B`, the process `X_t = (t_0 + t, x_0 + B_t)` is the Itô diffusion in `ℝ²` with
`b = (1, 0)` and `σ = (0, 1)ᵀ`. -/
theorem isItoDiffusion_graph_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (t₀ x₀ : ℝ) :
    IsItoDiffusion (fun t ω ↦ !₂[t₀ + t, x₀ + B t ω 0]) (fun _ ↦ !₂[1, 0])
      (fun _ i _ ↦ ![0, 1] i) 0 !₂[t₀, x₀] B ℱ P := by
  sorry

/-- **The generator of the graph of Brownian motion is the heat operator** (Øksendal, Example
7.3.5): for a `C²` function `f(t, x)` with compact support and the process
`X_t = (t_0 + t, x_0 + B_t)`, `A f = ∂f/∂t + ½ ∂²f/∂x²` at `(t_0, x_0)`. -/
theorem hasGeneratorAt_graph_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (t₀ x₀ : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    HasGeneratorAt (fun t ω ↦ !₂[t₀ + t, x₀ + B t ω 0]) P f !₂[t₀, x₀]
      (deriv (fun t ↦ f !₂[t, x₀]) t₀ + iteratedDeriv 2 (fun y ↦ f !₂[t₀, y]) x₀ / 2) := by
  sorry

end AnalysisBase.Stochastic
