# Fidelity Audit: `AG-Euclidean-Disk`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §2 (line 387) and Proposition 4.2 (lines 849–852).

- For center $c = (x_0, y_0) \in \mathbb{R}^2$ and radius $R > 0$, the open Euclidean disk is
  $$B_R(c) = \{(x, y) \in \mathbb{R}^2 : (x - x_0)^2 + (y - y_0)^2 < R^2\}.$$

## 2. Table of binders and hypotheses

The definition `CrowdCollision.euclDisk` has two parameters:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(c : ℝ × ℝ)` | `source` | Center $(x_0, y_0) \in \mathbb{R}^2$ (line 851). |
| `(R : ℝ)` | `source` | Radius $R \in \mathbb{R}$ (line 851). |

## 3. Definition verdicts

- **Body:** `{p | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 < R ^ 2}` matches the Euclidean disk verbatim (explicitly avoiding Mathlib's sup-norm `Metric.ball` on `ℝ × ℝ`).
- **Carrier / type:** Returns `Set (ℝ × ℝ)`.
- **Well-definedness independently of representatives:** Pointwise set comprehension; no representatives involved.
- **Characterization vs. consistency:** Exact characterization of the open Euclidean disk for $R > 0$.
- **Arbitrary choice / junk values:** No `Classical.choose`. For $R < 0$, `R ^ 2 = (-R) ^ 2 > 0` yields the disk of radius $|R|$; all theorems explicitly require `0 < R` (for $R = 0$ it is empty).

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Euclidean-Disk.md` and `CrowdCollision.euclDisk` match §2 and Proposition 4.2 verbatim.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Euclidean-Disk`.
