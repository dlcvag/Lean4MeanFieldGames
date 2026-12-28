---
type: "definition"
title: "The radial stream function and its dual field"
summary: "$\\psi_*=\\kappa\\theta$ and $Z=(-\\cos2\\theta,\\sin2\\theta)$ on the annular sector."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.sectorStream", "CrowdCollision.sectorField"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

On the [[AG-Annular-Sector|annular sector]], with the angle branch $\theta_\alpha$: $\psi_*:=\kappa\,\theta_\alpha$ (sectorStream), the stream function of the radial flow, and $Z:=(-\cos2\theta_\alpha,\ \sin2\theta_\alpha)$ (sectorField), a field of unit length.

## Why it matters

They are the objects of [[AG-Sector-Radial-Flow]]; $Z$ is the dual certificate that would prove minimality.

## Fidelity

Section 6.1, `prop:radial_sector_minimum` and its proof (l. 2197–2283). $Z$ and $\psi_*$ are written in Cartesian coordinates through $\theta_\alpha$; the paper gives them in polar coordinates (FINDINGS, Proposition 6.1).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.sectorStream`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.sectorStream (κ α : ℝ) (p : ℝ × ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
