# SEMICONCAVE-SUPERGRADIENTS: report

File: `lean/AnalysisBase/Convex/SemiconcaveSupergradients.lean` (about 300 lines). All five
results proved, no `sorry`, standard axioms only. Adapted from existing one-dimensional proofs
(global supergradient inequality by doubling, second differences by an antitone auxiliary
function); the convergence of supergradients uses the test direction `(d - pₙ)/‖d - pₙ‖`, so no
compactness and no finite dimension.

## Statements and changes from TASK.md

* `IsSemiconcaveWith`, `IsSupergradient` as proposed (new definitions).
* `le_add_inner_add_of_isSupergradient` and `inner_sub_le_of_isSupergradient`: the hypothesis
  `0 ≤ C` is dropped. It is not needed: the error term `-C/2 t² ‖k‖²` is bounded by `|C|/2 t² ‖k‖²`
  which vanishes after the doubling limit.
* `eq_of_isSupergradient_of_hasGradientAt` and `tendsto_supergradient` need `[CompleteSpace E]`,
  only because `HasGradientAt` does (Hilbert space); no finite dimension. The hypothesis `0 ≤ C`
  of `tendsto_supergradient` is dropped (replaced by `|C|` in the proof).
* `tendsto_supergradient`: uniform convergence as in the proposed signature, `w'` having gradient
  `d` at `y`.
* Result 5: `abs_second_diff_le_of_fderiv_fderiv_le` with `ContDiff ℝ 2 f` and
  `∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ B` (operator norm of the second derivative);
  plus `isSemiconcaveWith_of_fderiv_fderiv_le`.

## New definitions (owner approval needed)

`AnalysisBase.Convex.IsSemiconcaveWith`, `AnalysisBase.Convex.IsSupergradient`.

## Doubts

None known.
