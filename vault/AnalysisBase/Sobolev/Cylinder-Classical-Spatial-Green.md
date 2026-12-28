---
type: "theorem"
title: "Spatial Green formula for periodic C1 tests on the cylinder"
summary: "For periodic C1 cylinder tests, spatial integration by parts over the cylinder has no boundary term."
tags: ["analysis", "sobolev-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.CylinderGreen.spatial_green_c1"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderGreen"
task: "CYLINDER-CLASSICAL-SPATIAL-GREEN"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $T\in\mathbb R$, let $u,v$ be [[Cylinder-Test-Function|periodic $C^1$ cylinder
tests]], and let $i\in\{1,\dots,d\}$. With $\mu_{d,T}$ the [[Cylinder-Measure|cylinder measure]],
$$
\int(\partial_i u)\,v\,d\mu_{d,T}=-\int u\,\partial_i v\,d\mu_{d,T}.
$$

## Why it matters

It shows that classical tests have the expected
[[Cylinder-Weak-Derivatives|weak spatial derivatives]], with no time-face condition.

## Proof idea

All integrands are bounded, so Fubini applies on the [[Cylinder-Measure]]. For each time,
transfer the torus integral to the unit cell and apply [[Torus-C1-Cell-Integration-By-Parts]]
to the time slices of $u$ and $v$.

## Fidelity

Brezis, Corollary 8.10, printed p. 215, applied coordinatewise; a periodic-cylinder
adaptation. All real $T$ are allowed; for $T\le0$ both sides vanish.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderGreen`

**Lean:** `AnalysisBase.Sobolev.CylinderGreen.spatial_green_c1`, in `AnalysisBase.Sobolev.CylinderGreen`

```lean
AnalysisBase.Sobolev.CylinderGreen.spatial_green_c1 {d : ℕ} (T : ℝ)
  (u v : AnalysisBase.Sobolev.Cylinder.C1PeriodicTest d) (i : Fin d) :
  ∫ (z : ℝ × UnitAddTorus (Fin d)),
      u.spaceDeriv i z * v.toCylinder z ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T =
    -∫ (z : ℝ × UnitAddTorus (Fin d)),
        u.toCylinder z * v.spaceDeriv i z ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T
```

**Proof record:** [[Cylinder-Classical-Spatial-Green.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Test-Function]]
<!-- generated:end -->
