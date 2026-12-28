# Report: `GPV-TRANSPORT-PUSHFORWARD`

## Summary

Formalized and proved Proposition 1.2 (printed p. 11) of Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), in `lean/PDEBase/FokkerPlanck/TransportPushforward.lean` (namespace `PDEBase.FokkerPlanck`), with exact signatures documented in `docs/proposals/GPV-TRANSPORT-PUSHFORWARD.md`.

## What was stated and proved

- **`PDEBase.FokkerPlanck.transport_pushforward_solution`** (GPV Proposition 1.2, printed p. 11):
  For a probability measure `m₀` on `EuclideanSpace ℝ (Fin d)`, a jointly continuous vector field `b : ℝ^d × ℝ → ℝ^d`, and a flow `Φ : ℝ → ℝ^d → ℝ^d` satisfying `Φ 0 x = x`, `HasDerivAt (fun s => Φ s x) (b (Φ t x) t) t`, and `Continuous (Φ t)` for all `t`, the push-forward `m t := m₀.map (Φ t)` satisfies:
  1. `m 0 = m₀`, and `IsProbabilityMeasure (m t)` for every `t : ℝ`.
  2. Weak continuity in `t`: for every bounded continuous `ψ : ℝ^d → ℝ`, `t ↦ ∫ x, ψ x ∂(m t)` is continuous.
  3. Differential form of the transport equation: for every `φ ∈ C¹(ℝ^d × ℝ)` vanishing outside `K × ℝ` for some compact `K ⊆ ℝ^d`, and every `t : ℝ`, both `x ↦ φ x t` and `x ↦ deriv (fun s => φ x s) t + fderiv ℝ (fun y => φ y t) x (b x t)` are integrable with respect to `m t`, and
     `HasDerivAt (fun s => ∫ x, φ x s ∂(m s)) (∫ x, (deriv (fun s => φ x s) t + fderiv ℝ (fun y => φ y t) x (b x t)) ∂(m t)) t`.
  4. Distributional form (GPV (1.17)): for every `T : ℝ` and every `φ` as above with `φ x T = 0` for all `x`,
     `-(∫ t in (0 : ℝ)..T, ∫ x, (deriv (fun s => φ x s) t + fderiv ℝ (fun y => φ y t) x (b x t)) ∂(m t)) = ∫ x, φ x 0 ∂m₀`.

## Search of Mathlib and existing library

- `lean/AnalysisBase/TimeSpaces/CauchyLipschitz.lean` and `lean/AnalysisBase/FunctionalAnalysis/GlobalCauchyLipschitz.lean` provide global existence and uniqueness for *autonomous* Lipschitz vector fields `F : E → E` on Banach spaces, whereas Proposition 1.2 considers a time-dependent vector field `b(x, t)`. Accordingly, the flow `Φ` is taken as an explicit hypothesis.
- `lean/PDEBase/FokkerPlanck/TransportConstant.lean` treats the constant-coefficient transport equation for `C¹` functions.
- `lean/PDEBase/FokkerPlanck/ContinuityEquationSuperposition.lean` and `ContinuityEquationPathMeasure.lean` treat the 1D quantile superposition representation of solutions; the general push-forward by a flow on `ℝ^d` was not present.
- The proof uses Mathlib's `MeasureTheory.Measure.map`, `MeasureTheory.integral_map`, `MeasureTheory.continuous_of_dominated`, `MeasureTheory.continuousOn_of_dominated`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, and `intervalIntegral.integral_eq_sub_of_hasDerivAt`.

## New definitions

None. All helper lemmas are `private`.

## Remaining work / uncertainties

None. Every part of Proposition 1.2 is proved without `sorry` or extra axioms.

## Verification

- `lake build PDEBase.FokkerPlanck.TransportPushforward check_axioms`: passed (0 errors, 0 style warnings).
- `lake exe check_axioms PDEBase.FokkerPlanck.TransportPushforward`: `check_axioms: OK (11 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (11217 declarations in 470 modules)`, `check_axioms: OK (10378 declarations)`, `coherence: 462 notes, 0 problems`).
