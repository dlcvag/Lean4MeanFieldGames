---
type: "theorem"
title: "Radial flow through a curved passage (Proposition 6.1)"
summary: "With the lifting $\\kappa\\theta$ on an annular sector, $\\kappa>0$, the radial stream function $\\psi_*=\\kappa\\theta$ minimizes $J$ on $\\mathcal A$ and $\\mathcal J$ on $\\mathcal B$, and both minima are $\\frac{2\\kappa\\alpha}{\\pi}\\log(R/\\rho)$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.sectorStream_isMin"]
challenge: "Challenges.Papers.AshrafyanGomes2026.MainTheorems"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $0< \rho< R$, $0< \alpha< 2\pi$ and $\kappa>0$, let $\Omega$ be the [[AG-Annular-Sector|annular sector]], and let [[AG-Sector-Stream|$\psi_*=\kappa\theta$]] be the radial stream function, also used as the lifting $\psi_b=\kappa\theta$. Then $\psi_*$ lies in [[AG-Class-A|$\mathcal A$]] and in [[AG-Class-B|$\mathcal B$]], $J[\psi_*]\le J[\chi]$ for every $\chi\in\mathcal A$ and $\mathcal J[\psi_*]\le\mathcal J[\chi]$ for every $\chi\in\mathcal B$, and
$$J[\psi_*]=\mathcal J[\psi_*]=\frac{2\kappa\alpha}{\pi}\log\frac R\rho,$$
so both minima are attained by $\psi_*$ and equal $\frac{2\kappa\alpha}{\pi}\log\frac R\rho$ (here $J$ is the energy of [[AG-Class-A]]).

## Why it matters

These are all the explicit ingredients of the proof of Proposition 6.1. With the optimality condition of Proposition 5.8 they give minimality of the radial flow, an example where the optimal flow has nonzero energy and is determined by the geometry.

## Proof idea

Computed in Cartesian coordinates from $\partial_x\theta=-y/r^2$, $\partial_y\theta=x/r^2$ (the paper computes in polar coordinates, FINDINGS); the energy uses the polar change of variables on the sector as in the paper: $J[\psi_*]=\pi^{-1}\int_0^\alpha\int_\rho^R\frac{2\kappa}{r^2}r\,dr\,d\theta$. The natural boundary condition holds at every point since $Z$ depends on $2\theta$ only: for $\nu=\pm e(\theta)$, $2Z_1\nu_1\nu_2+Z_2(\nu_1^2-\nu_2^2)=-\sin2\theta\cos2\theta+\sin2\theta\cos2\theta=0$, and the same for the tangent normals with the opposite sign.

Minimality is the paper's: Proposition 5.8 ([[AG-Dense-Duality]]) with this $Z$, which is smooth on a neighbourhood of the closed sector, has $|Z|=1$, the interior equation, and $Z\cdot TD^2\psi_*=|TD^2\psi_*|$. Its hypotheses on the domain are checked on the sector: it has Lipschitz boundary (flat charts on the rays, charts along the circles on the arcs, and at the four corners a chart rotated by $(3/5,4/5)$ whose graph is the larger of a line and an arc of circle), and at every boundary point but the corners its outward normal is $\pm e(\theta)$ or $\pm(-\sin\theta,\cos\theta)$, so the natural boundary condition holds arclength-almost everywhere. Since $\psi_*=\psi_b$, $\psi_*-\psi_b=0\in W^{1,1}_0$.

## Fidelity

Proposition 6.1, `prop:radial_sector_minimum` (l. 2197–2283).

- **Minimality** (`sectorStream_isMin`) is stated as in the paper: membership of $\psi_*$ in $\mathcal A$ and $\mathcal B$ for the lifting $\kappa\theta$, minimality of $J$ on $\mathcal A$ and of $\mathcal J$ on $\mathcal B$, and the value of both minima. The paper's proof applies Proposition 5.8 and says the natural boundary condition holds "on the boundary"; the Lean checks it at arclength-almost every boundary point, the corners being four points, and checks that the sector has Lipschitz boundary, which the paper takes for granted.
- **Energy.** `denseEnergy` is the integral of the pointwise intensity, not the distributional energy of [[AG-Class-A]] (see [[AG-Collision-Intensity]]); they agree here since $\psi_*$ is smooth on a neighbourhood of the closed sector, and `sectorStream_isMin` states the value for the energies of [[AG-Class-A]] and [[AG-Class-B]].
- **Branch.** The paper's $\theta$ is the branch $\theta_\alpha$ of [[AG-Annular-Sector]]; the paper says "a smooth branch" and the Lean fixes one.
- **$\rho<R$** is assumed for the energy statement only.
- **Natural boundary condition.** Stated at every point, for the normals $\pm e(\theta)$ and $\pm(-\sin\theta,\cos\theta)$, not only on the boundary of the sector; this is the paper's "since $Z$ depends on $2\theta$ only" read as a statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.MainTheorems`

**Lean:** `CrowdCollision.sectorStream_isMin`, in `Papers.AshrafyanGomes2026.SectorMin`

```lean
CrowdCollision.sectorStream_isMin {ρ R α κ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hα : 0 < α)
  (hα' : α < 2 * Real.pi) (hκ : 0 < κ) :
  CrowdCollision.sectorStream κ α ∈
      CrowdCollision.classA (CrowdCollision.annularSector ρ R α) (CrowdCollision.sectorStream κ α) ∧
    CrowdCollision.sectorStream κ α ∈
        CrowdCollision.classB (CrowdCollision.annularSector ρ R α)
          (CrowdCollision.sectorStream κ α) ∧
      (∀
          χ ∈
            CrowdCollision.classA (CrowdCollision.annularSector ρ R α)
              (CrowdCollision.sectorStream κ α),
          CrowdCollision.energyA (CrowdCollision.annularSector ρ R α)
              (CrowdCollision.sectorStream κ α) ≤
            CrowdCollision.energyA (CrowdCollision.annularSector ρ R α) χ) ∧
        (∀
            χ ∈
              CrowdCollision.classB (CrowdCollision.annularSector ρ R α)
                (CrowdCollision.sectorStream κ α),
            CrowdCollision.energyB (CrowdCollision.annularSector ρ R α)
                (CrowdCollision.sectorStream κ α) ≤
              CrowdCollision.energyB (CrowdCollision.annularSector ρ R α) χ) ∧
          CrowdCollision.energyA (CrowdCollision.annularSector ρ R α)
                (CrowdCollision.sectorStream κ α) =
              2 * κ * α / Real.pi * Real.log (R / ρ) ∧
            CrowdCollision.energyB (CrowdCollision.annularSector ρ R α)
                (CrowdCollision.sectorStream κ α) =
              ENNReal.ofReal (2 * κ * α / Real.pi * Real.log (R / ρ))
```

**Proof record:** [[AG-Sector-Radial-Flow.proof]]

## Lean dependencies

- [[AG-Annular-Sector]]
- [[AG-Class-A]]
- [[AG-Class-B]]
- [[AG-Sector-Stream]]
<!-- generated:end -->
