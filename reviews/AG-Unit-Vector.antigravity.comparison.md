# Fidelity Audit: `AG-Unit-Vector`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §2 (`etheta`, lines 390–392).

- For $\theta \in \mathbb{R}$, $e(\theta) := (\cos\theta, \sin\theta)$, paired with the Euclidean inner product $a \cdot b := a_1 b_1 + a_2 b_2$ on $\mathbb{R}^2$.

## 2. Table of binders and hypotheses

The note covers three definitions (`CrowdCollision.ePlane`, `CrowdCollision.dotPlane`, `CrowdCollision.unitVec`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(θ : ℝ)` (`ePlane`, `unitVec`) | `source` | Angle $\theta \in \mathbb{R}$ (`etheta`, line 391). |
| `(a : ℝ × ℝ)` (`dotPlane`) | `standing` | First planar vector $a = (a_1, a_2) \in \mathbb{R}^2$ (§2, standard Euclidean dot product). |
| `(b : ℝ × ℝ)` (`dotPlane`) | `standing` | Second planar vector $b = (b_1, b_2) \in \mathbb{R}^2$ (§2, standard Euclidean dot product). |

## 3. Definition verdicts

- **Body:** `ePlane θ = (cos θ, sin θ)`, `unitVec θ = ![cos θ, sin θ]`, and `dotPlane a b = a.1 * b.1 + a.2 * b.2` match `etheta` and the Euclidean inner product on $\mathbb{R}^2$ verbatim.
- **Carrier / type:** `ePlane` returns `ℝ × ℝ`, `unitVec` returns `Fin 2 → ℝ`, and `dotPlane` returns `ℝ`.
- **Well-definedness independently of representatives:** Explicit elementary formulas; no representatives involved.
- **Characterization vs. consistency:** Exact characterizations of $e(\theta)$ (in the two vector types used by the package) and the Euclidean dot product on $\mathbb{R}^2$.
- **Arbitrary choice / junk values:** No `Classical.choose` and no junk values.

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Unit-Vector.md` and `CrowdCollision.ePlane`, `CrowdCollision.dotPlane`, `CrowdCollision.unitVec` match §2 verbatim.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Unit-Vector`.
