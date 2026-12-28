/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FirstExitTime
import AnalysisBase.Spec.Stochastic.ItoDiffusion

/-!
# Challenge: first exit times, hitting distributions and the mean value property (Øksendal, 7.2)

Target statements for Øksendal, *Stochastic Differential Equations*, Example 7.2.2 and the part
"Hitting distribution, harmonic measure and the mean value property" of Section 7.2, (7.2.6) to
(7.2.9).

The first exit time `τ_H = inf {t > 0 ; X_t ∉ H}` is `firstExitTime H 0 fun t ↦ X t ω`, and
`τ_H^a = inf {t > a ; X_t ∉ H}` is `firstExitTime H a fun t ↦ X t ω`. Both have values in
`WithTop ℝ≥0`, and `untopA` reads a finite value as a real number.

* `isStoppingTime_firstExitTime_of_isOpen`: Example 7.2.2, for an open set `U` and a process with
  continuous paths that starts in `U`. No null sets are added to the filtration.
* `isStoppingTime_firstExitTime`: Example 7.2.2, for any Borel set `H`, when the filtration is
  right-continuous and contains the sets of measure `0`.
* `indicator_firstExitTime_shift`: (7.2.6), for each path and each value `a` of the time `α`.
* `firstExitTime_eq_of_closure_subset`: the identity `τ_H^α = τ_H` for `α = τ_G`, which is (7.2.7).
* `mem_frontier_of_firstExitTime_eq`: a path that starts in `G` is in `∂G` at the time `τ_G`.
* `aemeasurable_firstExitTime`, `aemeasurable_comp_firstExitTime`: `τ_H` and `X_{τ_H}` are random
  variables, for every Borel set `H`, up to a null set. So the harmonic measure
  `μ^x_G(F) = Q^x[X_{τ_G} ∈ F]` of a Borel set `G` is `P.map` of `X_{τ_G}`.
* `ae_firstExitTime_ne_top_of_isItoDiffusion`: if `τ_H` is finite for the diffusion from `x`, then
  it is for the diffusion from `y`, for `μ^x_G`-almost every `y`, so that `E^y[f(X_{τ_H})]` has its
  meaning for these `y`.
* `integral_comp_firstExitTime_eq_integral_frontier`: the mean value property (7.2.8), (7.2.9),
  `E^x[f(X_{τ_H})] = ∫_{∂G} E^y[f(X_{τ_H})] dμ^x_G(y)`, for all Borel sets `G` and `H` with
  `closure G ⊆ H` and all `x ∈ G`. The book's `G ⊂⊂ H` asks also that `closure G` be compact.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **The first exit time from an open set is a stopping time** (Øksendal, Example 7.2.2): if `X` is
adapted to `ℱ`, every path is continuous and every path starts in the open set `U`, then
`τ_U = inf {t > 0 ; X_t ∉ U}` is a stopping time for `ℱ`. -/
theorem isStoppingTime_firstExitTime_of_isOpen {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E} (hX : Adapted ℱ X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) {U : Set E} (hU : IsOpen U) (hX0 : ∀ ω, X 0 ω ∈ U) :
    IsStoppingTime ℱ fun ω ↦ firstExitTime U 0 fun t ↦ X t ω := by
  sorry

/-- **The first exit time from a Borel set is a stopping time** (Øksendal, Example 7.2.2): let `ℱ`
be right-continuous and contain the sets of measure `0`, and let `X` be adapted to `ℱ` with almost
every path continuous. For every Borel set `H`, `τ_H = inf {t > 0 ; X_t ∉ H}` is a stopping time
for `ℱ`. -/
theorem isStoppingTime_firstExitTime {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {P : Measure Ω} [IsFiniteMeasure P]
    (hℱ : ∀ N, P N = 0 → MeasurableSet[ℱ 0] N) {X : ℝ≥0 → Ω → E} (hX : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {H : Set E} (hH : MeasurableSet H) :
    IsStoppingTime ℱ fun ω ↦ firstExitTime H 0 fun t ↦ X t ω := by
  sorry

/-- **The shift and first exit times** (Øksendal, (7.2.6)): let `η(v) = g(v_{τ_H}) 1_{τ_H < ∞}` for
a path `v`. For the path `w` after the time `a`, `η` is `g(w_{τ_H^a}) 1_{τ_H^a < ∞}`, with
`τ_H^a = inf {t > a ; w_t ∉ H}`. At a path with `α(ω) = a < ∞` this is
`θ_α η = g(X_{τ_H^α}) 1_{τ_H^α < ∞}`. -/
theorem indicator_firstExitTime_shift {E : Type*} (H : Set E) (g : E → ℝ) (w : ℝ≥0 → E)
    (a : ℝ≥0) :
    {v | firstExitTime H 0 v ≠ ⊤}.indicator (fun v ↦ g (v (firstExitTime H 0 v).untopA))
        (fun r ↦ w (a + r)) =
      {v | firstExitTime H a v ≠ ⊤}.indicator (fun v ↦ g (v (firstExitTime H a v).untopA)) w := by
  sorry

/-- **The first exit time after `τ_G`** (Øksendal, (7.2.7)): if `closure G ⊆ H` and the path `w` is
continuous and leaves `G` at the time `τ_G = a < ∞`, then `τ_H^a = τ_H`: the first exit time from
`H` after `τ_G` is the first exit time from `H`. -/
theorem firstExitTime_eq_of_closure_subset {E : Type*} [TopologicalSpace E] {G H : Set E}
    (hGH : closure G ⊆ H) {w : ℝ≥0 → E} (hw : Continuous w) {a : ℝ≥0}
    (ha : firstExitTime G 0 w = a) : firstExitTime H a w = firstExitTime H 0 w := by
  sorry

/-- **A path leaves `G` through `∂G`** (Øksendal, p. 123): a continuous path that starts in `G` is
in the boundary of `G` at the first exit time from `G`, if that time is finite. -/
theorem mem_frontier_of_firstExitTime_eq {E : Type*} [TopologicalSpace E] {G : Set E}
    {w : ℝ≥0 → E} (hw : Continuous w) (h0 : w 0 ∈ G) {a : ℝ≥0} (ha : firstExitTime G 0 w = a) :
    w a ∈ frontier G := by
  sorry

/-- **First exit times are random variables**: for a Borel set `H` and a process with almost every
path continuous, `τ_H^a = inf {t > a ; X_t ∉ H}` is measurable up to a null set. -/
theorem aemeasurable_firstExitTime {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ≥0 → Ω → E} (hX : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {H : Set E} (hH : MeasurableSet H) (a : ℝ≥0) :
    AEMeasurable (fun ω ↦ firstExitTime H a fun t ↦ X t ω) P := by
  sorry

/-- **The place of exit is a random variable**: for a Borel set `H` and a process with almost every
path continuous, `X` at the time `τ_H^a = inf {t > a ; X_t ∉ H}` is measurable up to a null set. -/
theorem aemeasurable_comp_firstExitTime {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ≥0 → Ω → E} (hX : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {H : Set E} (hH : MeasurableSet H) (a : ℝ≥0) :
    AEMeasurable (fun ω ↦ X (firstExitTime H a fun t ↦ X t ω).untopA ω) P := by
  sorry

/-- **The exit time is finite from the boundary of `G`** (Øksendal, p. 123): let `X` be the Itô
diffusion started at `x`, and let `Y y`, `y ∈ ℝⁿ`, be Itô diffusions with the same coefficients,
`Y y` started at `y`. Let `G` and `H` be Borel sets with `closure G ⊆ H`. If `τ_H < ∞` almost surely
for `X`, then, for almost every `y` for the harmonic measure `μ^x_G`, the law of `X_{τ_G}`, also
`τ_H < ∞` almost surely for `Y y`. -/
theorem ae_firstExitTime_ne_top_of_isItoDiffusion {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    {B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m)} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
    {Y : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P')
    {G H : Set (EuclideanSpace ℝ (Fin n))} (hG : MeasurableSet G) (hH : MeasurableSet H)
    (hGH : closure G ⊆ H) (hτ : ∀ᵐ ω ∂P, firstExitTime H 0 (fun t ↦ X t ω) ≠ ⊤) :
    ∀ᵐ y ∂(P.map fun ω ↦ X (firstExitTime G 0 fun t ↦ X t ω).untopA ω),
      ∀ᵐ ω' ∂P', firstExitTime H 0 (fun t ↦ Y y t ω') ≠ ⊤ := by
  sorry

/-- **The mean value property** (Øksendal, (7.2.8), (7.2.9)): let `X` be the Itô diffusion started
at `x`, and let `Y y`, `y ∈ ℝⁿ`, be Itô diffusions with the same coefficients, `Y y` started at `y`.
Let `G` and `H` be Borel sets with `closure G ⊆ H`, let `x ∈ G`, and suppose that `τ_H < ∞` almost
surely. For a bounded Borel function `f`, let `φ(y) = E^y[f(X_{τ_H})]`. Then
`φ(x) = ∫_{∂G} φ(y) dμ^x_G(y)`, where the harmonic measure `μ^x_G` of `X` on `∂G` is the law of
`X_{τ_G}`. -/
theorem integral_comp_firstExitTime_eq_integral_frontier {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    {B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m)} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
    {Y : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P')
    {G H : Set (EuclideanSpace ℝ (Fin n))} (hG : MeasurableSet G) (hH : MeasurableSet H)
    (hGH : closure G ⊆ H) (hx : x ∈ G)
    (hτ : ∀ᵐ ω ∂P, firstExitTime H 0 (fun t ↦ X t ω) ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) (hfb : ∃ M, ∀ y, |f y| ≤ M) :
    ∫ ω, f (X (firstExitTime H 0 fun t ↦ X t ω).untopA ω) ∂P =
      ∫ y in frontier G, ∫ ω', f (Y y (firstExitTime H 0 fun t ↦ Y y t ω').untopA ω') ∂P'
        ∂(P.map fun ω ↦ X (firstExitTime G 0 fun t ↦ X t ω).untopA ω) := by
  sorry

end AnalysisBase.Stochastic
