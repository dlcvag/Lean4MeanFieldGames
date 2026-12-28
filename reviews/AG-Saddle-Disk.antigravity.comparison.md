# Fidelity Audit: `AG-Saddle-Disk`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §6.4 (lines 2523, 2546, 2612).

- Centered open disk: $\Omega = \{(x, y) \in \mathbb{R}^2 : x^2 + y^2 < R^2\}$ ($R > 0$).
- Perturbed saddle family: $\psi_t(x, y) := \kappa xy + t xy (R^2 - x^2 - y^2)$.
- Centered disk kernel generator: $q_0(x, y) := (x^2 + y^2 - R^2)/2$.

## 2. Table of binders and hypotheses

The note covers three definitions (`CrowdCollision.disk`, `CrowdCollision.diskFamily`, `CrowdCollision.diskKernel`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(R : ℝ)` (all three definitions) | `source` | Disk radius $R$ (§6.4, line 2523). |
| `(κ : ℝ)` (`diskFamily`) | `source` | Saddle strength parameter $\kappa$ (§6.4, line 2527). |
| `(t : ℝ)` (`diskFamily`) | `source` | Perturbation parameter $t$ (§6.4, line 2544). |
| `(p : ℝ × ℝ)` (`diskFamily`, `diskKernel`) | `source` | Point $(x, y) \in \mathbb{R}^2$ (§6.4, lines 2546 and 2612). |

## 3. Definition verdicts

- **Body:** `disk R = {p | p.1 ^ 2 + p.2 ^ 2 < R ^ 2}`, `diskFamily κ R t p = κ * p.1 * p.2 + t * p.1 * p.2 * (R ^ 2 - p.1 ^ 2 - p.2 ^ 2)`, and `diskKernel R p = (p.1 ^ 2 + p.2 ^ 2 - R ^ 2) / 2` match §6.4 verbatim.
- **Carrier / type:** `disk` returns `Set (ℝ × ℝ)`; `diskFamily` and `diskKernel` return `ℝ`.
- **Well-definedness independently of representatives:** Explicit set comprehension and polynomials; no representatives involved.
- **Characterization vs. consistency:** Exact characterizations of the centered disk, perturbed saddle family, and kernel generator.
- **Arbitrary choice / junk values:** No `Classical.choose` and no junk values (for $R > 0$; for $R < 0$, `disk R` equals `disk |R|`, and theorems explicitly assume `0 < R`).

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Saddle-Disk.md` and the three Lean definitions match §6.4 verbatim.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Saddle-Disk`.
