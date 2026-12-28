# Report: EG-CONVEX-GRADIENT-BOUND

## What was stated and proved

All three remaining results of Evans and Gariepy, *Measure Theory and Fine Properties of
Functions*, revised edition (2015), Theorem 6.7 (printed pp. 267–270, PDF pp. 282–285), were stated
and proved without `sorry` or extra axioms in `lean/AnalysisBase/Convex/ConvexGradientBound.lean`
(`namespace AnalysisBase.Convex`), matching the exact signatures in
`docs/proposals/EG-CONVEX-GRADIENT-BOUND.md`:

1. **`exists_const_lipschitzOnWith_average_of_convexOn`** (Theorem 6.7(ii), gradient estimate in
   Lipschitz form, printed p. 267):
   for each `n : ℕ` there exists `C : ℝ` with `0 ≤ C` such that every convex
   `f : EuclideanSpace ℝ (Fin n) → ℝ` satisfies
   `LipschitzOnWith (Real.toNNReal ((C / r) * ⨍ y in closedBall x r, |f y|)) f (closedBall x (r / 2))`
   for all `x` and `0 < r`.
2. **`exists_const_norm_fderiv_le_average_of_convexOn`** (Theorem 6.7(ii), gradient estimate at
   points of differentiability, printed p. 267):
   with `C ≥ 0` depending only on `n`, for every convex `f : EuclideanSpace ℝ (Fin n) → ℝ`, every
   `x`, every `0 < r`, every `z ∈ closedBall x (r / 2)`, and every
   `f' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ` with `HasFDerivAt f f' z`,
   `‖f'‖ ≤ (C / r) * ⨍ y in closedBall x r, |f y|`.
3. **`sndFDeriv_symm_and_nonneg_of_convexOn`** (Theorem 6.7(iii), printed p. 267):
   for every convex `C²` function `f : EuclideanSpace ℝ (Fin n) → ℝ` (`ConvexOn ℝ univ f`,
   `ContDiff ℝ 2 f`) and every `x : EuclideanSpace ℝ (Fin n)`, the second Fréchet derivative
   `fderiv ℝ (fderiv ℝ f) x` is symmetric (`fderiv ℝ (fderiv ℝ f) x v w =
   fderiv ℝ (fderiv ℝ f) x w v`) and positive semidefinite (`0 ≤ fderiv ℝ (fderiv ℝ f) x v v`).
   Theorem 6.7(iii) in the book is purely classical (`f ∈ C²(ℝⁿ)`); second derivatives as Radon
   measures belong to Theorem 6.8 (printed p. 271), not Theorem 6.7.

**Note on radii:** Both estimates in Theorem 6.7(ii) of Evans–Gariepy use the exact same pair of
balls `(B(x, r / 2), B(x, r))`. Applying `exists_const_abs_le_average_of_convexOn` directly on
`closedBall x r` only bounds `|f|` on `closedBall x (r / 2)`, which would yield the Lipschitz bound
on `closedBall x (r / 4)`. Applying `exists_const_abs_le_average_of_convexOn` instead to the shifted
balls `closedBall w (r / 4) ⊆ closedBall x r` for `w ∈ closedBall x (3 * r / 4)` bounds `|f|` on
`closedBall x (3 * r / 4)` by `(C₀ * 4 ^ n) * ⨍_{closedBall x r} |f|`, and the ray-extension secant
step (Step 2 of the book's proof, p. 268) then gives `LipschitzOnWith` on
`closedBall x (5 * r / 8) ⊇ closedBall x (r / 2)` — recovering the book's exact radii
`(B(x, r / 2), B(x, r))` and placing every `z ∈ closedBall x (r / 2)` inside the open neighborhood
`ball z (r / 8) ⊆ closedBall x (5 * r / 8)` so `HasFDerivAt.le_of_lipschitzOn` applies up to the
boundary of `closedBall x (r / 2)`.

## What Mathlib or the library already had

- **Mathlib:**
  - `ConvexOn.locallyLipschitz` and `ConvexOn.exists_lipschitzOnWith_of_isBounded` cover
    Theorem 6.7(i) (qualitative local Lipschitz continuity).
  - `HasFDerivAt.le_of_lipschitzOn` bounds `‖f'‖` from a local Lipschitz constant on a neighborhood.
  - `ContDiffAt.isSymmSndFDerivAt` gives symmetry of `fderiv ℝ (fderiv ℝ f) x` for `C²` functions,
    and `ConvexOn.monotoneOn_deriv` gives monotonicity of 1D derivatives of convex functions.
- **Library (`lean/AnalysisBase/Convex/ConvexLocalBounds.lean`):**
  - `AnalysisBase.Convex.exists_const_abs_le_average_of_convexOn` proves the first inequality of
    Theorem 6.7(ii) (`sup_{B(x, r / 2)} |f| ≤ C ⨍_{B(x, r)} |f|`).

## What was left out

Nothing from Theorem 6.7 was left out (part (i) is in Mathlib, the first estimate of part (ii) is in
`ConvexLocalBounds.lean`, and both forms of the second estimate of part (ii) plus part (iii) are
proved here).

## New definitions

None.

## Uncertainties

None.
