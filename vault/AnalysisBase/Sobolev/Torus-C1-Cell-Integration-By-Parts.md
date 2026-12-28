---
type: "theorem"
title: "Integration by parts over the periodic cell"
summary: "For C1 integer-periodic functions, integration by parts over the unit cell has no boundary term."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.CylinderGreen.periodic_cell_integration_by_parts_c1"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderGreen"
task: "TORUS-C1-CELL-INTEGRATION-BY-PARTS"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $f,g:\mathbb R^d\to\mathbb R$ be $C^1$ and
[[Smooth-Periodic-Function|$\mathbb Z^d$-periodic]], and let
$i\in\{1,\dots,d\}$, with $\partial_i$ the classical partial derivative and $(0,1]^d$ the
[[Torus-Measure|unit cell]]. Then
$$
\int_{(0,1]^d}\partial_i f\,g\,dx=-\int_{(0,1]^d}f\,\partial_i g\,dx.
$$

## Why it matters

This is the spatial integration by parts on the torus, used in
[[Cylinder-Classical-Spatial-Green]] to show that classical tests have the expected weak spatial
derivatives.

## Proof idea

Apply [[Torus-C1-Integral-Partial-Derivative-Zero]] to the periodic $C^1$ product $fg$ and
expand $\partial_i(fg)=(\partial_i f)g+f\partial_i g$. Both terms are continuous, hence integrable
on the bounded cell.

## Fidelity

Brezis, Corollary 8.10, printed p. 215, coordinatewise with periodic cancellation; a project
adaptation to the unit cell `euclideanCell d` with Lebesgue measure. For $d=0$ the statement is
vacuous. The note sits with the torus material although the proof is in `CylinderGreen`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderGreen`

**Lean:** `AnalysisBase.Sobolev.CylinderGreen.periodic_cell_integration_by_parts_c1`, in `AnalysisBase.Sobolev.CylinderGreen`

```lean
AnalysisBase.Sobolev.CylinderGreen.periodic_cell_integration_by_parts_c1 {d : ℕ}
  {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
  (hfp : AnalysisBase.Domains.IsPeriodic f) (hgp : AnalysisBase.Domains.IsPeriodic g) (i : Fin d) :
  ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
      AnalysisBase.Domains.partialDeriv i f x * g x =
    -∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
        f x * AnalysisBase.Domains.partialDeriv i g x
```

**Proof record:** [[Torus-C1-Cell-Integration-By-Parts.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
