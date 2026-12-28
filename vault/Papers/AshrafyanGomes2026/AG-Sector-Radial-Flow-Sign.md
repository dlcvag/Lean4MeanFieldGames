---
type: "theorem"
title: "Radial flow through a curved passage, either direction (Proposition 6.1)"
summary: "For every $\\kappa\\ne0$, $\\psi_*=\\kappa\\theta$ minimizes $J$ on $\\mathcal A$ and $\\mathcal J$ on $\\mathcal B$, with minimum $\\frac{2|\\kappa|\\alpha}{\\pi}\\log\\frac R\\rho$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.sectorStream_isMin_of_ne"]
challenge: "Challenges.Papers.AshrafyanGomes2026.Supplementary"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $0\lt\rho\lt R$, $0\lt\alpha\lt2\pi$ and $\kappa\ne0$, let $\Omega$ be the [[AG-Annular-Sector|annular sector]] and $\psi_*=\kappa\theta$ the [[AG-Sector-Stream|radial stream function]], taken as the lifting. Then $\psi_*$ lies in [[AG-Class-A|$\mathcal A$]] and in [[AG-Class-B|$\mathcal B$]], it minimizes $J$ on $\mathcal A$ and $\mathcal J$ on $\mathcal B$, and both minima are $\frac{2|\kappa|\alpha}{\pi}\log\frac R\rho$.

## Why it matters

It completes Proposition 6.1, whose statement and proof ([[AG-Sector-Radial-Flow]]) take $\kappa>0$, an outward flow: the paper says after the proof that the inward flow, $\kappa<0$, has the same minimizer with $|\kappa|$ in the value.

## Proof idea

As the paper says: negating the stream function reverses the prescribed flux and leaves $J$ and $\mathcal J$ unchanged. $\psi\mapsto-\psi$ maps $\mathcal A$ and $\mathcal B$ with lifting $\psi_b$ onto those with lifting $-\psi_b$, since a density of $TD^2(-\psi)$ is minus one of $TD^2\psi$, and $|TD^2(-\psi)|(\Omega)=|TD^2\psi|(\Omega)$ by testing against $-\Phi$. So the case $\kappa<0$ follows from the case $-\kappa>0$ of [[AG-Sector-Radial-Flow]].

## Fidelity

Lines 2284–2290, after Proposition 6.1 (`prop:radial_sector_minimum`). The statement for $\kappa>0$ is [[AG-Sector-Radial-Flow]], and the hypotheses are the same. The case $\alpha=\pi/2$, minimum $|\kappa|\log(R/\rho)$ (line 2297), is the value at $\alpha=\pi/2$ and is not stated separately. $\kappa=0$ is excluded, as in the paper.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary`

**Lean:** `CrowdCollision.sectorStream_isMin_of_ne`, in `Papers.AshrafyanGomes2026.SectorSign`

```lean
CrowdCollision.sectorStream_isMin_of_ne {ρ R α κ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hα : 0 < α)
  (hα' : α < 2 * Real.pi) (hκ : κ ≠ 0) :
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
              2 * |κ| * α / Real.pi * Real.log (R / ρ) ∧
            CrowdCollision.energyB (CrowdCollision.annularSector ρ R α)
                (CrowdCollision.sectorStream κ α) =
              ENNReal.ofReal (2 * |κ| * α / Real.pi * Real.log (R / ρ))
```

**Proof record:** [[AG-Sector-Radial-Flow-Sign.proof]]

## Lean dependencies

- [[AG-Annular-Sector]]
- [[AG-Class-A]]
- [[AG-Class-B]]
- [[AG-Sector-Stream]]
<!-- generated:end -->
