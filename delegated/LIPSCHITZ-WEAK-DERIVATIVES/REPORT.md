# Report for LIPSCHITZ-WEAK-DERIVATIVES

## Summary of Work

We stated and proved all three target theorems in `lean/AnalysisBase/Sobolev/LipschitzWeak.lean` (`namespace AnalysisBase.Sobolev`) and documented their proposals in `docs/proposals/LIPSCHITZ-WEAK-DERIVATIVES.md`:

1. `AnalysisBase.Sobolev.lipschitz_weak_gradient` (`Lipschitz-Weak-Gradient`):
   Proved from Mathlib's Rademacher theorem (`LipschitzWith.ae_differentiableAt`), line-derivative local integrability (`LipschitzWith.locallyIntegrable_lineDeriv`), and line-derivative integration by parts (`LipschitzWith.integral_lineDeriv_mul_eq`), together with the identification of the Euclidean norm of the gradient vector `(fderiv ℝ u x (EuclideanSpace.single i 1))_i` with the dual operator norm `‖fderiv ℝ u x‖ ≤ L`.
2. `AnalysisBase.Sobolev.bounded_weak_gradient_lipschitz` (`Bounded-Weak-Gradient-Lipschitz`):
   Proved by mollifying `u` with a sequence of normalized smooth bump functions `(stdBump n k).normed volume`, computing `fderiv` of the convolution via `HasCompactSupport.hasFDerivAt_convolution_right` and `convolution_precompR_apply`, transferring the derivative to the weak gradient `g` via the weak-derivative hypothesis, bounding the Fréchet derivative of each mollification by `L`, passing to the almost-everywhere limit via `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`, and extending from the full-measure convergence set to all of `ℝⁿ` via `LipschitzOnWith.extend_real`.
3. `AnalysisBase.Sobolev.local_lipschitz_iff_local_bounded_weak_gradient` (`Local-Lipschitz-Iff-Local-Bounded-Weak-Gradient`):
   - For the forward direction (`→`), for any compact `K ⊆ U` (including `K = tsupport φ`), we sandwich `K ⊆ interior K' ⊆ K' ⊆ U` with `K'` compact (`exists_compact_between`), obtain a Lipschitz bound on `K'` (`LocallyLipschitzOn.exists_lipschitzOnWith_of_compact`), extend `v|_{K'}` globally to `ℝⁿ` (`LipschitzOnWith.extend_real`), and apply `lipschitz_weak_gradient` to the global extension `w` (which agrees with `v` on the open neighborhood `interior K'` of `K`).
   - For the converse direction (`←`), we define `v x := limUnder atTop (fun k => ((stdBump n k).normed volume ⋆[lsmul ℝ ℝ, volume] u) x)`. On each ball `ball x₁ r` with `closedBall x₁ (2 * r) ⊆ U`, the mollification of `u` agrees for `(stdBump n k).rOut < r` with the mollification of the globally integrable cutoff `(closedBall x₁ (2 * r)).indicator u`, is eventually `L`-Lipschitz on `ball x₁ r`, and converges almost everywhere on `ball x₁ r` to `u`, hence converges pointwise everywhere on `ball x₁ r` to `v`.

## Uncertainties and Notes

- None. All three statements are proved in full generality on `EuclideanSpace ℝ (Fin n)` with explicit local integrability, differentiability, and compact-support hypotheses ensuring that no integral or derivative is vacuous.
- Verified with `lake build AnalysisBase.Sobolev.LipschitzWeak check_axioms`, `lake exe check_axioms AnalysisBase.Sobolev.LipschitzWeak`, and `python3 tools/mfg.py check`.
