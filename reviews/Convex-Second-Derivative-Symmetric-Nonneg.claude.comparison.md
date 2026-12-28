# Convex-Second-Derivative-Symmetric-Nonneg: Claude comparison

Verdict: PASS. The Lean is Evans-Gariepy Theorem 6.7(iii): for convex f in C^2(R^n), D^2 f(x) is symmetric and nonnegative definite at every x. Under `ContDiff ℝ 2 f` the iterated `fderiv` is the genuine Hessian, so `fderiv`'s junk value does not enter.

## Premises (from the source)

Source: Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed. 2015, `literature/books/foundations/EvansGariepy2015.pdf`, Section 6.3, Theorem 6.7(iii), printed p. 267 (proof Step 8, p. 270).

- Standing conventions: Definition 6.3: f : R^n -> R convex on all of R^n.
- Hypotheses: f convex and f in C^2(R^n).
- Conclusion: D^2 f >= 0 on R^n, i.e. for each x, D^2 f(x) is a nonnegative definite symmetric matrix.
- Quantification: ∀ f convex C^2, ∀ x. No constants.

## Comparison with the note and the Lean

Lean (`lean/AnalysisBase/Convex/ConvexGradientBound.lean`, line 267) and challenge (`Challenges/AnalysisBase/Convex/ConvexGradientBound.lean`) are the same:

`(hf : ConvexOn ℝ univ f) (hsmooth : ContDiff ℝ 2 f) (x) : (∀ v w, fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v) ∧ (∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v)`.

- `ContDiff ℝ 2 f` is C^2 on R^n. Then `fderiv ℝ f` is C^1, hence differentiable, so `fderiv ℝ (fderiv ℝ f) x` is the true second derivative, a bilinear form whose matrix is D^2 f(x). No junk value.
- The two conjuncts are "symmetric" and "nonnegative definite" (v^T D^2 f(x) v >= 0 for all v).
- Note against Lean: the Statement is the same, and the Fidelity cites Theorem 6.7(iii).
- Vacuity: f(x) = ‖x‖² is convex and C^2.
- Weak target: this is all of (iii).

| Binder or hypothesis | Classification | Why |
|---|---|---|
| `n : ℕ` | source | dimension |
| `f : EuclideanSpace ℝ (Fin n) → ℝ` | source | f : R^n -> R |
| `hf : ConvexOn ℝ univ f` | source | convex, Definition 6.3 |
| `hsmooth : ContDiff ℝ 2 f` | source | f in C^2(R^n) |
| `x : EuclideanSpace ℝ (Fin n)` | source | "for each x in R^n" |
| `v w : EuclideanSpace ℝ (Fin n)` (in the conclusion) | source | the matrix's quadratic and bilinear forms |

## Constants and witnesses

None: the conclusion is a pointwise property, as in the source.

## Mechanical warnings

No `Prop`-valued definition with no arguments appears; only Mathlib definitions are used.
