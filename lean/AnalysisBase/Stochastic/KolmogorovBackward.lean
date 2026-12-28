/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.Generator
import AnalysisBase.Spec.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.DiffusionOperator
import AnalysisBase.Stochastic.DynkinFormula
import AnalysisBase.Stochastic.HittingDistribution
import AnalysisBase.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.TimeIntegralPrimitive

/-! # Kolmogorov's backward equation

Øksendal, *Stochastic Differential Equations*, (8.1.1) and Theorem 8.1.1 a): for an Itô diffusion
`X` with generator `A` and a `C²` function `f` with compact support, the function
`u(t, x) = E^x[f(X_t)]` satisfies `∂u/∂t = A u` and `u(0, x) = f(x)`.

**Proof.** Dynkin's formula at the constant time `t`, with Fubini's theorem, gives
`u(t, x) = f(x) + ∫_0^t E^x[A f(X_s)] ds`. The integrand is continuous in `s`, since `A f = L f` is
bounded and continuous and almost every path is continuous, so (8.1.1) is the fundamental theorem of
calculus. By the Markov property `E^x[u(t, X_r)] = E^x[f(X_{r+t})] = u(r + t, x)`. So the quotient
`(E^x[u(t, X_r)] - u(t, x)) / r` in the definition of `A u(t, ·)(x)` is a difference quotient of
`u(·, x)` at `t`, and tends to `∂u/∂t`.

## Main results

* `AnalysisBase.Stochastic.hasDerivWithinAt_integral_comp_of_isItoDiffusion`: (8.1.1).
* `AnalysisBase.Stochastic.kolmogorov_backward_of_isItoDiffusion`: Theorem 8.1.1 a). -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace AnalysisBase.Stochastic

/-- **The time derivative of `E^x[f(X_t)]`** (Øksendal, (8.1.1)): let `X` be the Itô diffusion
`dX_t = b(X_t) dt + σ(X_t) dB_t` started at `x`, and let `f` be a `C²` function with compact
support. Then `t ↦ E[f(X_t)]` is differentiable on `[0, ∞)`, and its derivative at `t` is
`E[A f(X_t)]`, where `A f = L f` is the right side of (7.3.3). -/
theorem hasDerivWithinAt_integral_comp_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (t : ℝ≥0) :
    HasDerivWithinAt (fun s : ℝ ↦ ∫ ω, f (X s.toNNReal ω) ∂P)
      (∫ ω, diffusionOperator b σ f (X t ω) ∂P) (Set.Ici 0) t := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨D, hD⟩ := hX.exists_lipschitz
  have hg : Continuous (diffusionOperator b σ f) :=
    continuous_diffusionOperator (continuous_of_lipschitz hD).1 (continuous_of_lipschitz hD).2 hf
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support (hasCompactSupport_diffusionOperator hfc)
  have hm : Measurable (Function.uncurry fun (s : ℝ≥0) ω ↦ diffusionOperator b σ f (X s ω)) :=
    hg.measurable.comp hX.measurable
  -- `s ↦ E[L f(X_s)]` is continuous
  have hc : Continuous fun s : ℝ≥0 ↦ ∫ ω, diffusionOperator b σ f (X s ω) ∂P := by
    refine continuous_of_dominated (bound := fun _ ↦ M)
      (fun s ↦ hm.of_uncurry_left.aestronglyMeasurable)
      (fun s ↦ ae_of_all _ fun ω ↦ hM _) (integrable_const M) ?_
    filter_upwards [hX.ae_continuous] with ω hω using hg.comp hω
  -- Dynkin's formula at the constant time `t`
  have hdyn : ∀ t : ℝ≥0, ∫ ω, f (X t ω) ∂P =
      f x + ∫ s, ∫ ω, diffusionOperator b σ f (X s ω) ∂P ∂(timeVolume 0 t) := fun t ↦ by
    have ht : ∫⁻ _ : Ω, (t : ℝ≥0∞) ∂P < ∞ := by
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.coe_lt_top
    have h : ∫ ω, f (X t ω) ∂P = f x +
        ∫ ω, ∫ s, diffusionOperator b σ f (X s ω) ∂(timeVolume 0 t) ∂P :=
      integral_comp_stoppedValue_eq_of_isItoDiffusion hX hf hfc (isStoppingTime_const ℱ t) ht
    rw [h, integral_integral_swap]
    exact Integrable.of_bound (hm.comp measurable_swap).aestronglyMeasurable M
      (ae_of_all _ fun p ↦ hM _)
  exact hasDerivWithinAt_of_eq_add_integral_timeVolume hc hdyn t

/-- **Kolmogorov's backward equation** (Øksendal, Theorem 8.1.1 a)): let `X y` be the Itô diffusion
`dX_t = b(X_t) dt + σ(X_t) dB_t` started at `y`, let `f` be a `C²` function with compact support,
and let `u(t, y) = E^y[f(X_t)]` (8.1.2). Then `u(0, x) = f(x)` (8.1.4). For every `t` and `x` the
function `u(t, ·)` is in `D_A(x)`, and `∂u/∂t = A u` at `(t, x)` (8.1.3), where `A` is the generator
of the diffusion, applied to `u(t, ·)`. Both sides are `E^x[A f(X_t)]`. -/
theorem kolmogorov_backward_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ t y, u t y = ∫ ω, f (X y t ω) ∂P) :
    (∀ x, u 0 x = f x) ∧ ∀ t x,
      HasDerivWithinAt (fun s : ℝ ↦ u s.toNNReal x)
          (∫ ω, diffusionOperator b σ f (X x t ω) ∂P) (Set.Ici 0) t ∧
        HasGeneratorAt (X x) P (u t) x (∫ ω, diffusionOperator b σ f (X x t ω) ∂P) := by
  have := (hX 0).brownian.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hfc
  refine ⟨fun x ↦ ?_, fun t x ↦ ?_⟩
  · have h : (fun ω ↦ f (X x 0 ω)) =ᵐ[P] fun _ ↦ f x :=
      (hX x).ae_eq_initial.mono fun ω hω ↦ by simp only [hω]
    rw [hu, integral_congr_ae h, integral_const, probReal_univ, one_smul]
  have hD : HasDerivWithinAt (fun s : ℝ ↦ u s.toNNReal x)
      (∫ ω, diffusionOperator b σ f (X x t ω) ∂P) (Set.Ici 0) t := by
    simp only [hu]
    exact hasDerivWithinAt_integral_comp_of_isItoDiffusion (hX x) hf hfc t
  -- the Markov property: `E^x[u(t, X_r)] = u(r + t, x)`
  have hM : ∀ r : ℝ≥0, Integrable (fun ω ↦ u t (X x r ω)) P ∧
      ∫ ω, u t (X x r ω) ∂P = u (r + t) x := fun r ↦ by
    have h := condExp_comp_ae_eq_of_isItoDiffusion (hX x) hX hf.continuous.measurable
      ⟨C, hC⟩ r t
    have h' : P[fun ω ↦ f (X x (r + t) ω) | ℱ r] =ᵐ[P] fun ω ↦ u t (X x r ω) :=
      h.trans (ae_of_all _ fun ω ↦ (hu t _).symm)
    refine ⟨integrable_condExp.congr h', ?_⟩
    rw [← integral_congr_ae h', integral_condExp (ℱ.le r), hu]
  refine ⟨hD, Eventually.of_forall fun r ↦ (hM r).1, ?_⟩
  -- the quotient for the generator is a difference quotient of `u(·, x)` at `t`
  rw [hasDerivWithinAt_iff_tendsto_slope] at hD
  have hc : Tendsto (fun r : ℝ≥0 ↦ ((r + t : ℝ≥0) : ℝ)) (𝓝[>] 0)
      (𝓝[Set.Ici 0 \ {(t : ℝ)}] (t : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun r : ℝ≥0 ↦ ((r + t : ℝ≥0) : ℝ)) (𝓝 0) (𝓝 ((0 + t : ℝ≥0) : ℝ)) :=
        (NNReal.continuous_coe.comp (continuous_id.add continuous_const)).tendsto 0
      rw [zero_add] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      refine ⟨(r + t).2, fun h ↦ (Set.mem_Ioi.1 hr).ne' ?_⟩
      have h1 : r + t = t := NNReal.coe_injective h
      exact add_eq_right.1 h1
  refine (hD.comp hc).congr fun r ↦ ?_
  simp [slope_def_field, (hM r).2]

end AnalysisBase.Stochastic
