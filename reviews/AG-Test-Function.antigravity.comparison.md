# Fidelity Audit: `AG-Test-Function`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §5.1 (line 1113, $C_c^\infty(\Omega)$).

- On an open set $\Omega \subseteq \mathbb{R}^2$, a test function $\varphi \in C_c^\infty(\Omega)$ is an infinitely differentiable function with compact support contained in $\Omega$.

## 2. Table of binders and hypotheses

The definition `CrowdCollision.IsTestFn` has two parameters:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(Ω : Set (ℝ × ℝ))` | `standing` | Planar open domain $\Omega \subseteq \mathbb{R}^2$ (§2, line 362). |
| `(φ : ℝ × ℝ → ℝ)` | `standing` | Candidate test function $\varphi$ (§5.1, line 1113). |

## 3. Definition verdicts

- **Body:** `ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω` matches $C_c^\infty(\Omega)$ verbatim (extending by zero outside `tsupport φ` identifies smooth functions on $\Omega$ with compact support in $\Omega$ with smooth functions on $\mathbb{R}^2$ whose topological support is compact and contained in $\Omega$).
- **Carrier / type:** Returns `Prop`.
- **Well-definedness independently of representatives:** Pointwise predicate on functions $\mathbb{R}^2 \to \mathbb{R}$; no representatives involved.
- **Characterization vs. consistency:** Exact characterization of $C_c^\infty(\Omega)$ for open $\Omega \subseteq \mathbb{R}^2$.
- **Arbitrary choice / junk values:** No `Classical.choose` and no junk values.

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Test-Function.md` and `CrowdCollision.IsTestFn` match standard $C_c^\infty(\Omega)$ verbatim.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Test-Function`.
