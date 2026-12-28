# Fidelity comparison: Euler-Lagrange-Equations

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is Evans, Theorem 1 of §3.3.1, for a minimizer over the source's admissible class `C^2([0,t];ℝ^n)` with fixed endpoints, with `L` weakened from smooth to `C^2` (a true generalization, sketched below) and the conclusion on the open interval, where the source's derivative is two-sided. No `excess` hypothesis, and no junk value makes a hypothesis or the conclusion vacuous.

## Source premises (read before the Lean)

Evans, *Partial Differential Equations*, 2nd ed., `literature/books/foundations/Evans2010.pdf` (text checked in the repository's `evans.txt`, normalized), §3.3.1(a), printed pp. 115–117.

- Standing: `L : ℝ^n × ℝ^n → ℝ` is "a given smooth function", written `L(v, x)`; `D_vL`, `D_xL` are the partial gradients.
- Fixed `x, y ∈ ℝ^n` and `t > 0`. Action `I[w] = ∫_0^t L(ẇ(s), w(s)) ds` on `A = {w ∈ C^2([0,t];ℝ^n) : w(0) = y, w(t) = x}`.
- Hypothesis: there is `x(·) ∈ A` with `I[x] = min_{w ∈ A} I[w]`.
- Conclusion (4): `−d/ds (D_vL(ẋ(s), x(s))) + D_xL(ẋ(s), x(s)) = 0`; the extracted text reads `(0 < s < t)` (the printed relation may be `≤`; at the endpoints it follows from the interior by continuity in any case).
- Quantifiers: for all `n`, smooth `L`, `t > 0`, endpoints, and minimizer `x`; pointwise conclusion, no constants.

## Note against source

The note states the source's theorem with endpoints written as `w(0) = x(0)`, `w(t) = x(t)` (the same class `A`), `L ∈ C^2`, `n ∈ ℕ`, and conclusion on `(0,t)` together with differentiability of the momentum. It discloses each difference. Nothing is lost: the endpoint values follow from the open-interval statement by continuity of `ẋ, ẍ` on `[0,t]`.

## Lean against note

The challenge `Challenges.PDEBase.Control.EulerLagrange` and `lean/PDEBase/Control/EulerLagrange.lean` (line 571) have identical signatures (checked after whitespace normalization).

- `ContDiffOn ℝ 2 w (Set.Icc 0 t)` with `t > 0` is `C^2([0,t])` (one-sided derivatives at the ends, `Icc` has unique derivatives); values outside `[0,t]` are irrelevant to every term.
- The action uses `derivWithin · (Set.Icc 0 t)`, the genuine derivative on `[0,t]`, continuous there, so `s ↦ L(ẇ(s), w(s))` is continuous on `[0,t]` and both interval integrals are genuine Riemann integrals, not the junk `0`.
- On `(0,t)`, `deriv x` is genuine (Icc is a neighbourhood). The conclusion asserts `DifferentiableAt` of the momentum before taking its `deriv`, so the outer derivative is not a default.
- `gradient` on `EuclideanSpace ℝ (Fin n)` is the Euclidean gradient; `L` is `C^2`, so both partial gradients are genuine.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` | source | dimension; `n = 0` is a trivial extra case |
| `L : ℝ^n × ℝ^n → ℝ` | source | the Lagrangian `L(v, x)` |
| `hL : ContDiff ℝ 2 L` | ruled | plan.md section 14 ("most general version: weakest hypotheses"); the source assumes smooth `L`; proof sketch below |
| `t : ℝ`, `ht : 0 < t` | source | fixed time `t > 0` |
| `x : ℝ → ℝ^n` | source | the minimizer |
| `hx_reg : ContDiffOn ℝ 2 x (Set.Icc 0 t)` | source | `x ∈ A ⊂ C^2([0,t];ℝ^n)` |
| `hx_min` (minimality over `C^2([0,t])` curves with the same endpoints) | source | (3): `I[x] = min_A I` |
| `s`, `s ∈ Set.Ioo 0 t` | source | the range of (4) |

Proof sketch for the `C^2` generalization: for `y ∈ C^∞_c((0,t);ℝ^n)`, `x + r y ∈ A`, and `i(r) = I[x + r y]` is differentiable at `0` by differentiation under the integral (`L ∈ C^1`, integrand continuous on the compact `[0,t] × [−1,1]`), so `0 = ∫ D_vL·ẏ + D_xL·y`. Since `L ∈ C^2` and `x ∈ C^2`, `s ↦ D_vL(ẋ(s), x(s))` is `C^1` on `[0,t]`, so integration by parts and the fundamental lemma give (4) on `(0,t)` with a genuine derivative. Only `C^2` regularity of `L` is used, so the general statement is true; the declaration also compiles without `sorry`.

## Constants and witnesses

None: the conclusion is pointwise in `s` and depends on `L, x, s` only, as in the source.

## Vacuity

Satisfiable by `L(v,q) = ½|v|^2`, `x ≡ 0`, `t = 1` (a minimizer since `I ≥ 0 = I[0]`). No division, no `Classical.choose`, no project definitions.
