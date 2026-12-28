# Fidelity Audit: `AG-Kernel-Polynomial`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §4.3, Lemma 4.1 (`eq:dense_distributional_kernel`, lines 777–782).

- For real constants $\alpha, \beta, \gamma, \delta \in \mathbb{R}$,
  $$q(x, y) := \frac{\alpha}{2}(x^2 + y^2) + \beta x + \gamma y + \delta.$$

## 2. Table of binders and hypotheses

The definition `CrowdCollision.kernelPoly` has five parameters:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(α : ℝ)` | `source` | Quadratic coefficient $\alpha$ (`eq:dense_distributional_kernel`, line 779). |
| `(β : ℝ)` | `source` | Linear $x$-coefficient $\beta$ (`eq:dense_distributional_kernel`, line 779). |
| `(γ : ℝ)` | `source` | Linear $y$-coefficient $\gamma$ (`eq:dense_distributional_kernel`, line 779). |
| `(δ : ℝ)` | `source` | Constant term $\delta$ (`eq:dense_distributional_kernel`, line 779). |
| `(p : ℝ × ℝ)` | `source` | Evaluation point $(x, y) \in \mathbb{R}^2$ (`eq:dense_distributional_kernel`, line 778). |

## 3. Definition verdicts

- **Body:** `α / 2 * (p.1 ^ 2 + p.2 ^ 2) + β * p.1 + γ * p.2 + δ` matches `eq:dense_distributional_kernel` verbatim.
- **Carrier / type:** Returns `ℝ`.
- **Well-definedness independently of representatives:** Explicit polynomial expression; no representatives involved.
- **Characterization vs. consistency:** Exact characterization of the kernel polynomial family.
- **Arbitrary choice / junk values:** No `Classical.choose` and no junk values.

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Kernel-Polynomial.md` and `CrowdCollision.kernelPoly` match `eq:dense_distributional_kernel` verbatim.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Kernel-Polynomial`.
