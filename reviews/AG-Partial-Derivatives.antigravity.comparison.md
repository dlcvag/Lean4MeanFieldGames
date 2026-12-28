# Fidelity Audit: `AG-Partial-Derivatives`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §2 (Notation, line 372).

- For a scalar function $f$ on $\mathbb{R}^2$, $Df = (\partial_x f, \partial_y f)$ denotes the gradient with partial derivatives $\partial_x f$ and $\partial_y f$.

## 2. Table of binders and hypotheses

The note covers two definitions (`CrowdCollision.dx` and `CrowdCollision.dy`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(f : ℝ × ℝ → ℝ)` (both definitions) | `source` | Scalar function $f$ on $\mathbb{R}^2$ (§2, line 371). |
| `(p : ℝ × ℝ)` (both definitions) | `source` | Evaluation point $(x, y) \in \mathbb{R}^2$ (§2, line 372). |

## 3. Definition verdicts

- **Body:** `dx f p = fderiv ℝ f p (1, 0)` and `dy f p = fderiv ℝ f p (0, 1)` match $\partial_x f(p)$ and $\partial_y f(p)$ verbatim whenever $f$ is Fréchet differentiable at $p$.
- **Carrier / type:** Both return `ℝ`.
- **Well-definedness independently of representatives:** Pointwise functions of `(f, p)`; no representatives involved.
- **Characterization vs. consistency:** Exact characterization of $\partial_x f$ and $\partial_y f$ for differentiable functions on $\mathbb{R}^2$.
- **Arbitrary choice / junk values:** No `Classical.choose`. Where $f$ is not Fréchet differentiable at $p$, `fderiv ℝ f p = 0`, returning `0` (transparently documented in the Fidelity section; all uses are on smooth test functions, polynomials, or smooth explicit examples).

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Partial-Derivatives.md` and `CrowdCollision.dx`, `CrowdCollision.dy` match §2 faithfully.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Partial-Derivatives`.
