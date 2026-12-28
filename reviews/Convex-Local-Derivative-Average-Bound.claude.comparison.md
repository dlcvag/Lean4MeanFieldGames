# Convex-Local-Derivative-Average-Bound: Claude comparison

Verdict: PASS. The Lean states the gradient half of Evans-Gariepy Theorem 6.7(ii) at every point of the closed ball B(x, r/2) where f has a Fréchet derivative, which is at least as strong as the source's ess sup bound (it implies it by Rademacher's theorem) and is true. The constant comes before f, x, r and z, so it depends only on n. Differentiability is an explicit `HasFDerivAt` witness, so `fderiv`'s junk value does not enter, and the ball average is a genuine average.

## Premises (from the source)

Source: Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed. 2015, `literature/books/foundations/EvansGariepy2015.pdf`, Section 6.3, Theorem 6.7(ii), printed p. 267.

- Standing conventions: Definition 6.3 (p. 266): f : R^n -> R is convex if f(λx + (1-λ)y) <= λf(x) + (1-λ)f(y) for all 0 <= λ <= 1 and x, y in R^n, so f is real valued and convex on all of R^n. B(x, r) denotes the closed ball (the book's notation; its interior is written B°(x, r)). ⨍ is the average with respect to L^n. Df is the gradient, which exists L^n-a.e. since f is locally Lipschitz (part (i)) and Rademacher's theorem.
- Hypotheses: f : R^n -> R convex.
- Conclusion: there is C depending only on n such that, for each ball B(x, r) in R^n, ess sup_{B(x, r/2)} |Df| <= (C/r) ⨍_{B(x,r)} |f| dy.
- Quantification: ∃ C (depending on n) ∀ f convex ∀ x ∀ r > 0. The radius is implicitly positive (a ball).

## Comparison with the note and the Lean

Lean (`lean/AnalysisBase/Convex/ConvexGradientBound.lean`, line 240) and challenge (`Challenges/AnalysisBase/Convex/ConvexGradientBound.lean`) have the same statement:

`∃ C : ℝ, 0 ≤ C ∧ ∀ f, ConvexOn ℝ univ f → ∀ x r, 0 < r → ∀ z ∈ closedBall x (r / 2), ∀ f', HasFDerivAt f f' z → ‖f'‖ ≤ (C / r) * ⨍ y in closedBall x r, |f y|`.

- `ConvexOn ℝ univ f` on `EuclideanSpace ℝ (Fin n)` is Definition 6.3.
- `closedBall` matches the book's closed balls B(x, r) and B(x, r/2).
- `‖f'‖` is the operator norm of a functional on Euclidean space, which equals the Euclidean norm |Df(z)| of the gradient.
- Pointwise versus ess sup: the Lean bounds |Df(z)| at every z in the closed ball where f is differentiable. Since f is differentiable a.e., this implies the source's ess sup bound; conversely it is true because the source's proof (Lipschitz on a slightly larger ball, then the derivative of a Lipschitz function at an interior point is bounded by its constant) gives it. So nothing is lost, and the statement is not weaker than the source. Points of the boundary sphere of B(x, r/2) are interior to B(x, 5r/8), so including them is fine.
- Junk values: no `fderiv`; the derivative is a given witness. The average `⨍` is `(volume (closedBall x r))⁻¹ • ∫`: a convex function on R^n is continuous, so |f| is integrable on the compact ball, and the ball has positive finite measure (for n = 0 the space is a point of measure 1). No junk integral or division by zero. C / r has r > 0.
- `0 ≤ C` is harmless (C may be enlarged).
- Note against Lean: the note's Statement matches the Lean exactly, including closed balls and the f' witness; the Fidelity section names the source theorem and the derivative form.
- Vacuity: f(y) = ‖y‖² is convex and differentiable everywhere, so the hypotheses are satisfiable.
- Weak target: Theorem 6.7(ii) has two inequalities; this note covers the second (gradient) one, and says so. The first (sup |f| bound) and the Lipschitz form are separate statements; this note does not present itself as the whole of (ii).

| Binder or hypothesis | Classification | Why |
|---|---|---|
| `n : ℕ` | source | dimension |
| `C : ℝ` with `0 ≤ C` (existential) | source | C depending only on n |
| `f : EuclideanSpace ℝ (Fin n) → ℝ` | source | f : R^n -> R |
| `ConvexOn ℝ univ f` | source | convex, Definition 6.3 |
| `x : EuclideanSpace ℝ (Fin n)` | source | centre of the ball |
| `r : ℝ`, `0 < r` | standing | a ball B(x, r) has positive radius |
| `z ∈ closedBall x (r / 2)` | source | points of B(x, r/2), the ess sup's domain |
| `f' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ` | source | Df(z) |
| `HasFDerivAt f f' z` | source | Df(z) is the derivative where it exists; the a.e. ess sup is over such points |

## Constants and witnesses

C may depend only on n; it is chosen before f, x, r, z and f'. This matches "a constant C, depending only on n". No witness is produced.

## Mechanical warnings

No `Prop`-valued definition with no arguments appears; the statement uses only Mathlib definitions.
