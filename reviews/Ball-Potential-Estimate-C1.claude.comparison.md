# Fidelity comparison: Ball-Potential-Estimate-C1

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is Evans–Gariepy Lemma 4.1 with the constant chosen before the ball, the point and the function, closed balls as in the source's notation, `1 ≤ p < ∞` (real `p`), and `C^1` read as "`C^1` near each point of the closed ball". That reading is no weaker in substance than the source's `C^1(B(x,r))`, by Whitney extension (below). No `excess` hypothesis, and no junk value can make the inequality hold vacuously.

## Source premises (read before the Lean)

Evans–Gariepy, revised edition 2015, `literature/books/foundations/EvansGariepy2015.pdf`, §4.5.2, Lemma 4.1, printed pp. 164–165.

- "For each `1 ≤ p < ∞` there exists a constant `C`, depending only on `n` and `p`, such that `∫_{B(x,r)} |f(y) − f(z)|^p dy ≤ C r^{n+p−1} ∫_{B(x,r)} |Df(y)|^p |y − z|^{1−n} dy` for all `B(x,r) ⊂ ℝ^n`, `f ∈ C^1(B(x,r))` and `z ∈ B(x,r)`."
- Notation (printed p. 294): `B(x,r) = {y : |x − y| ≤ r}`, the closed ball. `C^k(Ū)` is `C^k(U)` with derivatives up to order `k` locally uniformly continuous, i.e. extending continuously to `Ū`.
- Quantifiers: `∀ n, p ∃ C(n,p) ∀ x, r > 0 (balls), f, z`. `|Df|` is the Euclidean norm of the gradient.

## Note against source

The note states the inequality for closed balls, `r > 0`, `z` in the closed ball, real `p ≥ 1`, `C > 0` depending on `n, p` only, and `f` `C^1` in a neighbourhood of each point of the closed ball. It adds `n = 0` (trivial). It discloses the `C^1` reading.

## Lean against note

Identical to the challenge `Challenges.AnalysisBase.Sobolev.BallPotentialEstimate` and to the declaration in `lean/AnalysisBase/Sobolev/BallPotentialEstimate.lean` line 303 (checked verbatim).

- `∃ C, 0 < C ∧ ∀ x r, 0 < r → ∀ z ∈ closedBall x r, ∀ f, (∀ y ∈ closedBall x r, ContDiffAt ℝ 1 f y) → …`: constant before all other data, as in the source.
- `‖fderiv ℝ f y‖` is the operator norm of `Df(y) : ℝ^n → ℝ` on `EuclideanSpace`, equal to the Euclidean norm of the gradient.
- `‖y − z‖ ^ (1 − n)` is `Real.rpow`. At `y = z`, `0^(1−n)` is `1` for `n = 1` and `0` for `n ≥ 2`; `{z}` is null for `n ≥ 1`, so this does not affect the integral.
- `r ^ ((n : ℝ) + p − 1)` with `r > 0`: no sign issue.

## On the `C^1` hypothesis

Lean asks `ContDiffAt ℝ 1 f y` at each `y` of the closed ball, which is stronger than "`C^1` on the open ball with `Df` uniformly continuous". But for any `f` in the source's class, the closed ball is convex with non-empty interior, so by Whitney's extension theorem there is `g ∈ C^1(ℝ^n)` with `g = f` on the closed ball and `Dg = Df` on the open ball. Applying the Lean statement to `g` gives the source inequality for `f` (the sphere is null). So the Lean statement implies the source's, and the reading is a standard interpretation of `C^1` on a closed set rather than a narrowing.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` | source | dimension; `n = 0` is a trivial extra case |
| `p : ℝ` | source | exponent |
| `hp : 1 ≤ p` | source | `1 ≤ p < ∞` (finiteness automatic for real `p`) |
| `C`, `0 < C` (conclusion) | source | constant depending only on `n, p` |
| `x : EuclideanSpace ℝ (Fin n)` | source | centre |
| `r`, `0 < r` | source | radius of the ball `B(x,r)` |
| `z ∈ closedBall x r` | source | `z ∈ B(x,r)`, closed ball by the source's notation |
| `f : EuclideanSpace ℝ (Fin n) → ℝ` | source | real function |
| `∀ y ∈ closedBall x r, ContDiffAt ℝ 1 f y` | source | `f ∈ C^1(B(x,r))`, read as `C^1` near the closed ball; equivalent in content by Whitney extension (see above) |

## Vacuity and junk values

`fderiv` is evaluated only on the closed ball, where `f` is differentiable. If the right-hand integral were non-integrable, the Bochner integral would be 0 and the Lean claim would be stronger (LHS ≤ 0), not vacuous; in fact both integrands are integrable for `n ≥ 1` (`|y − z|^{1−n}` is locally integrable, `Df` is bounded on the compact ball), as the note records. For `n = 0` both sides are 0. Hypotheses are satisfiable by any `C^1` function.

## Constants and witnesses

`C` depends only on `n` and `p` (it is chosen before `x, r, z, f`). Matches the source.
