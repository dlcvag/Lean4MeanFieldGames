# Fidelity Audit: `AG-Sector-Stream`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §6.1, Proposition 6.1 (lines 2208 and 2258–2259).

- On an annular sector $\Omega = \{r e(\theta) : \rho < r < R,\ 0 < \theta < \alpha\}$ ($0 < \rho < R$, $0 < \alpha < 2\pi$):
  - $\psi_*(r e(\theta)) := \kappa \theta$,
  - $Z(r e(\theta)) := (-\cos(2\theta), \sin(2\theta))$.

## 2. Table of binders and hypotheses

The note covers two definitions (`CrowdCollision.sectorStream` and `CrowdCollision.sectorField`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(κ : ℝ)` (`sectorStream`) | `source` | Flux strength $\kappa$ (Proposition 6.1, line 2208). |
| `(α : ℝ)` (both definitions) | `source` | Sector opening angle $\alpha$, selecting the angle branch $\theta_\alpha$ (Proposition 6.1, line 2199). |
| `(p : ℝ × ℝ)` (both definitions) | `source` | Point $(x, y) \in \mathbb{R}^2$ (lines 2208 and 2258). |

## 3. Definition verdicts

- **Body:** `sectorStream κ α p = κ * sectorAngle α p` and `sectorField α p = (-cos (2 * sectorAngle α p), sin (2 * sectorAngle α p))` match $\psi_* = \kappa \theta$ and $Z = (-\cos 2\theta, \sin 2\theta)$ verbatim on the closed sector away from the origin.
- **Carrier / type:** `sectorStream` returns `ℝ`; `sectorField` returns `ℝ × ℝ`.
- **Well-definedness independently of representatives:** Explicit functions of `(κ, α, p)`; no representatives involved.
- **Characterization vs. consistency:** Exact characterization of $\psi_*$ and $Z$ on the sector (and on a neighborhood of $\overline\Omega$ for $0 < \alpha < 2\pi$, $\rho > 0$; in fact `sectorField` is even independent of the branch cut for $p \ne 0$ since $2\theta \pmod{2\pi}$ is well-defined on $\mathbb{R}^2 \setminus \{0\}$).
- **Arbitrary choice / junk values:** No `Classical.choose`. At $p = (0, 0)$ (outside the sector for $\rho > 0$), `sectorAngle` returns $\alpha/2$; all theorems assume $\rho > 0$ or $r > 0$.

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Sector-Stream.md` and `CrowdCollision.sectorStream`, `CrowdCollision.sectorField` match §6.1 faithfully.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Sector-Stream`.
