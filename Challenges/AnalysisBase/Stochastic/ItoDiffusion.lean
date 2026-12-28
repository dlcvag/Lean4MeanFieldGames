/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Spec.Stochastic.ItoDiffusion

/-!
# Challenge: Itô diffusions, existence, uniqueness, time-homogeneity and the Markov property

Target statements for Øksendal, *Stochastic Differential Equations*, Section 7.1, about the Itô
diffusions of Definition 7.1.1 (`IsItoDiffusion`): solutions `X^{s,x}` of
`dX_t = b(X_t) dt + σ(X_t) dB_t`, `t ≥ s`, `X_s = x` (7.1.4), with Lipschitz `b` and `σ` (7.1.5).

* `exists_isItoDiffusion` and `ae_eq_of_isItoDiffusion`: "We will denote the (unique) solution of
  (7.1.4) by `X_t = X_t^{s,x}`; `t ≥ s`." There is a diffusion from every point `x` at every time
  `s`, for every Brownian motion, and two of them agree at all times `t ≥ s`, almost surely.
* `exists_isItoDiffusion_shift`: (7.1.6), `v ↦ X_{s+v}^{s,x}` is the diffusion started at `x` at
  time `0`, for the Brownian motion `B_{s+v} - B_s`.
* `map_eq_map_of_isItoDiffusion`: time-homogeneity, `{X_{s+h}^{s,x}}_{h≥0}` and `{X_h^{0,x}}_{h≥0}`
  have the same distributions.
* `condExp_comp_ae_eq_of_isItoDiffusion`: the Markov property (7.1.8) of Theorem 7.1.2 at all times
  `t, h ≥ 0`, for diffusions. On a finite horizon it is the challenge `DiffusionMarkovProperty`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **Existence of Itô diffusions** (Øksendal, after Definition 7.1.1): let `b` and `σ` satisfy
(7.1.5), and let `B` be an `m`-dimensional Brownian motion for `ℱ`. For every time `s` and point `x`
there is an Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t`, `t ≥ s`, `X_s = x`. -/
theorem exists_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ} {D : ℝ}
    (hD : ∀ x y, ‖b x - b y‖ + Real.sqrt (∑ i, ∑ j, (σ x i j - σ y i j) ^ 2) ≤ D * ‖x - y‖)
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n), IsItoDiffusion X b σ s x B ℱ P := by
  sorry

/-- **Uniqueness of Itô diffusions** (Øksendal, after Definition 7.1.1): two Itô diffusions with the
same coefficients, Brownian motion and filtration, started at the same point `x` at the same time
`s`, agree at all times `t ≥ s`, almost surely. -/
theorem ae_eq_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {s : ℝ≥0}
    {x : EuclideanSpace ℝ (Fin n)} {X X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ s x B ℱ P) (hX' : IsItoDiffusion X' b σ s x B ℱ P) :
    ∀ᵐ ω ∂P, ∀ t ≥ s, X t ω = X' t ω := by
  sorry

/-- **A diffusion seen from its starting time** (Øksendal, (7.1.6)): if `X` is the Itô diffusion
started at `x` at time `s`, then `v ↦ X_{s+v}` is the Itô diffusion with the same coefficients
started at `x` at time `0`, for the Brownian motion `v ↦ B_{s+v} - B_s` and the filtration
`v ↦ ℱ_{s+v}`. -/
theorem exists_isItoDiffusion_shift {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {s : ℝ≥0}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ s x B ℱ P) :
    ∃ 𝒢 : Filtration ℝ≥0 mΩ, (∀ v, 𝒢 v = ℱ (s + v)) ∧
      IsItoDiffusion (fun v ω ↦ X (s + v) ω) b σ 0 x (fun v ω ↦ B (s + v) ω - B s ω) 𝒢 P := by
  sorry

/-- **Itô diffusions are time-homogeneous** (Øksendal, after (7.1.6)): let `X` and `X'` be Itô
diffusions with the same coefficients, started at the same point `x` at times `s` and `s'`,
possibly on different probability spaces. Then `{X_{s+h}}_{h≥0}` and `{X'_{s'+h}}_{h≥0}` have the
same law, as random elements of the space of all paths `ℝ≥0 → ℝⁿ` with the product σ-algebra, that
is, the same finite-dimensional distributions. The book's case is `s' = 0`. -/
theorem map_eq_map_of_isItoDiffusion {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m)} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
    {s s' : ℝ≥0} {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {X' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)} (hX : IsItoDiffusion X b σ s x B ℱ P)
    (hX' : IsItoDiffusion X' b σ s' x B' ℱ' P') :
    P.map (fun ω h ↦ X (s + h) ω) = P'.map (fun ω h ↦ X' (s' + h) ω) := by
  sorry

/-- **The Markov property for Itô diffusions** (Øksendal, Theorem 7.1.2): let `X` be the Itô
diffusion started at `x` at time `0`, and let `Y y`, `y ∈ ℝⁿ`, be Itô diffusions with the same
coefficients, `Y y` started at `y` at time `0`, on one probability space `(Ω', P')`. Then
`E[f(X_{t+h}) | ℱ_t](ω) = E'[f(Y y h)]` at `y = X_t(ω)` (7.1.8), for almost every `ω`, for every
bounded Borel function `f` and all `t, h ≥ 0`. The right side is the book's `E^{X_t(ω)}[f(X_h)]`. -/
theorem condExp_comp_ae_eq_of_isItoDiffusion {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    {B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m)} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
    {Y : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P')
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) (hfb : ∃ M, ∀ y, |f y| ≤ M)
    (t h : ℝ≥0) :
    P[fun ω ↦ f (X (t + h) ω) | ℱ t] =ᵐ[P] fun ω ↦ ∫ ω', f (Y (X t ω) h ω') ∂P' := by
  sorry

end AnalysisBase.Stochastic
