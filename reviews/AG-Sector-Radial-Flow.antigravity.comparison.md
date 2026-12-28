Verdict: PASS
Rechecked on 21 December 2026; `CrowdCollision.sectorStream_isMin` (`MainTheorems.lean:535-545`, `docs/SPEC_CHANGES.md`, 21 Dec 2026) is unchanged and is now the single headline target of this note (the 5 proof-step lemmas stay proved in the solution).

Note: `AG-Sector-Radial-Flow` (`vault/Papers/AshrafyanGomes2026/AG-Sector-Radial-Flow.md`)
Source: `ashrafyanQuantifyingMinimizingCollision2026` — Ashrafyan and Gomes (2026), *Quantifying and minimizing collision intensity in stationary crowd flow* (`literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`), Proposition 6.1 (`prop:radial_sector_minimum`, lines 2197–2283).
Challenge: `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean` (`CrowdCollision.sectorStream_isMin`).

## Source premises

Ashrafyan and Gomes (2026), Proposition 6.1 and its proof (lines 2197–2283):
- Parameters: $0 < \rho < R$, $0 < \alpha < 2\pi$, $\kappa > 0$.
- Domain: $\Omega = \{r e(\theta) : \rho < r < R,\ 0 < \theta < \alpha\}$ (`annularSector ρ R α`).
- Admissible classes $\mathcal{A}$ and $\mathcal{B}$ with lifting $\psi_b(r e(\theta)) = \kappa \theta$ (extending smoothly across $\Omega$ via a smooth angle branch $\theta$, fixed as `sectorAngle α` in `sectorStream κ α`).
- Proof ingredients and conclusions:
  - $Z(r e(\theta)) = (-\cos(2\theta), \sin(2\theta))$ has $\lvert Z \rvert = 1$, $TD^2 \psi_* = (2\kappa / r^2) Z$ on $\Omega$, and satisfies the interior equation $2 \partial_{xy} Z_1 + (\partial_{xx} - \partial_{yy}) Z_2 = 0$ on $\Omega$ (`sectorField_interior`);
  - $Z$ satisfies $2 Z_1 \nu_1 \nu_2 + Z_2(\nu_1^2 - \nu_2^2) = 0$ for $\nu = \pm e(\theta)$ and $\nu = \pm(-\sin\theta, \cos\theta)$ (`sectorField_natural_bc`, holding for every $r > 0, \theta$ since $Z$ depends only on $2\theta$);
  - $\mathcal{C}_*(r e(\theta)) = \frac{2\kappa}{\pi r^2}$ on $\Omega$ and $J[\psi_*] = \frac{2\kappa\alpha}{\pi}\log\frac{R}{\rho}$ (`denseEnergy_sectorStream`);
  - $\psi_*$ is smooth on a neighborhood of $\overline{\Omega}$ and agrees with $\kappa\theta$ on $\theta \in [0, \alpha]$, $r > 0$ (`sectorStream_smooth`);
  - $\psi_* \in \mathcal{A} \cap \mathcal{B}$, $\psi_*$ minimizes $J$ on $\mathcal{A}$ and $\mathcal{J}$ on $\mathcal{B}$, and both minima equal $\frac{2\kappa\alpha}{\pi}\log\frac{R}{\rho}$ (`sectorStream_isMin`).

Note: `paper_registry/misprints/AshrafyanGomes2026.md` lists no misprints.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{ρ R α κ : ℝ}` | source | Sector radii $\rho, R$, opening angle $\alpha$, and strength $\kappa$ from Proposition 6.1. |
| `(hρ : 0 < ρ)` | source | Matches $0 < \rho$ in Proposition 6.1. |
| `(hρR : ρ < R)` | source | Matches $\rho < R$ in Proposition 6.1. |
| `(hα : 0 < α) (hα' : α < 2 * π)` | source | Matches $0 < \alpha < 2\pi$ in Proposition 6.1. |
| `(hκ : 0 < κ)` | source | Matches $\kappa > 0$ in Proposition 6.1 (the $\kappa \ne 0$ extension is `AG-Sector-Radial-Flow-Sign`). |

## Conclusion, junk values, and vacuity

- **Conclusion:** `sectorStream_isMin` captures the full minimality assertion of Proposition 6.1: `sectorStream κ α ∈ classA (annularSector ρ R α) (sectorStream κ α)`, `∈ classB`, minimizing `energyA` on `classA` and `energyB` on `classB`, with exact minimum value `(2 * κ * α / π) * log (R / ρ)` (and its `ENNReal.ofReal`).
- **Junk values:** On `annularSector ρ R α` with `0 < ρ` and `α < 2 * π`, the sector lies inside the open `branchSet α` where `sectorAngle α` is $C^\infty$ and $p_1^2 + p_2^2 > \rho^2 > 0$, so `classA`/`energyA` take their non-junk branches. For `hρR : ρ < R`, `R / ρ > 1` and `annularSector ρ R α` is nonempty and open with compact closure in `branchSet α`.
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g., $\rho = 1, R = 2, \alpha = \pi, \kappa = 1$ gives minimum $2 \log 2$).
- **Coherence:** `mfg.py coherence` reports `1859 notes, 0 problems` with no warnings for `AG-Sector-Radial-Flow`.
