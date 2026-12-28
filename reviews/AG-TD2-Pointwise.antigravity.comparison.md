# Fidelity Audit: `AG-TD2-Pointwise`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §4.2 (`eq:TD2_definition_dense`, lines 698–703).

- For $\psi \in C^2(\overline\Omega)$, the second-order operator is $TD^2\psi := (2\psi_{xy}, \psi_{xx} - \psi_{yy})$, with Euclidean norm $|v| = \sqrt{v_1^2 + v_2^2}$ on $\mathbb{R}^2$.

## 2. Table of binders and hypotheses

The note covers two definitions (`CrowdCollision.TD2` and `CrowdCollision.euclNorm`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(ψ : ℝ × ℝ → ℝ)` (`TD2`) | `source` | Stream function $\psi$ (`eq:TD2_definition_dense`, line 700). |
| `(p : ℝ × ℝ)` (`TD2`) | `source` | Evaluation point $(x, y) \in \mathbb{R}^2$ (line 700). |
| `(v : ℝ × ℝ)` (`euclNorm`) | `standing` | Vector $v = (v_1, v_2) \in \mathbb{R}^2$ (Euclidean norm on $\mathbb{R}^2$, line 709). |

## 3. Definition verdicts

- **Body:** `TD2 ψ p = (2 * dx (dy ψ) p, dx (dx ψ) p - dy (dy ψ) p)` and `euclNorm v = √(v.1 ^ 2 + v.2 ^ 2)` match `eq:TD2_definition_dense` and the Euclidean norm on $\mathbb{R}^2$ verbatim.
- **Carrier / type:** `TD2` returns `ℝ × ℝ`; `euclNorm` returns `ℝ`.
- **Well-definedness independently of representatives:** Pointwise definitions; no representatives involved.
- **Characterization vs. consistency:** Exact characterization of the pointwise operator $TD^2\psi$ for $C^2$ functions and of the Euclidean norm on $\mathbb{R}^2$ (avoiding the sup norm of `ℝ × ℝ`).
- **Arbitrary choice / junk values:** No `Classical.choose`. `euclNorm` has no junk values (`v.1 ^ 2 + v.2 ^ 2 ≥ 0`). For non-$C^2$ functions `TD2` uses `fderiv` (which returns `0` where not differentiable); all theorems using `TD2` apply it to $C^\infty$ functions.

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-TD2-Pointwise.md` and `CrowdCollision.TD2`, `CrowdCollision.euclNorm` match §4.2 verbatim.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-TD2-Pointwise`.
