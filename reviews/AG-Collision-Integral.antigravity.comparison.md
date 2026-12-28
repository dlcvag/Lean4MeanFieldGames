# Fidelity Audit: `AG-Collision-Integral`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §3, Proposition 3.2 (`prop:collision_integral`, line 513), with §2 conventions $a^- := \max\{-a, 0\}$ (line 384) and $e(\theta) := (\cos\theta, \sin\theta)$ (line 391).

- For a real $2 \times 2$ matrix $A$ (symmetric in Proposition 3.2),
  $$I(A) := \int_0^{2\pi} \bigl(e(\theta)^\top A e(\theta)\bigr)^- \, d\theta.$$

## 2. Table of binders and hypotheses

The definition `CrowdCollision.collisionIntegral` has one parameter:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(A : Matrix (Fin 2) (Fin 2) ℝ)` | `source` | Real $2 \times 2$ matrix $A$ (Proposition 3.2, line 511; unbundled without symmetry in the definition, symmetry assumed in theorems). |

## 3. Definition verdicts

- **Body:** `∫ θ in (0 : ℝ)..2 * π, max (-(unitVec θ ⬝ᵥ (A *ᵥ unitVec θ))) 0` matches $\int_0^{2\pi} (e(\theta)^\top A e(\theta))^- \, d\theta$ verbatim.
- **Carrier / type:** Returns `ℝ`.
- **Well-definedness independently of representatives:** Direct function of `A : Matrix (Fin 2) (Fin 2) ℝ`; no representatives involved.
- **Characterization vs. consistency:** Exact characterization of $I(A)$.
- **Arbitrary choice / junk values:** No `Classical.choose` and no junk values; the integrand is continuous on $[0, 2\pi]$ for every matrix `A`, so the interval integral is always genuine.

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Collision-Integral.md` and `CrowdCollision.collisionIntegral` match Proposition 3.2 (line 513) verbatim.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Collision-Integral`.
