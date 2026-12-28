---
type: "theorem"
title: "Time Green formula for periodic C1 tests"
summary: "Time integration by parts on the cylinder for two periodic C1 tests, with both time boundary terms."
tags: ["analysis", "sobolev-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.CylinderGreen.green_c1"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderGreen"
task: "CYLINDER-CLASSICAL-TIME-GREEN"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $T\ge0$ and let $u,v$ be [[Cylinder-Test-Function|periodic $C^1$ cylinder tests]]. With $\mu_{d,T}$ the [[Cylinder-Measure|cylinder measure]] and
$dx$ the [[Torus-Measure|normalized torus measure]],
$$
\int u\,\partial_t v\,d\mu_{d,T}=\int_{\mathbb T^d}u(T,x)v(T,x)\,dx
-\int_{\mathbb T^d}u(0,x)v(0,x)\,dx-\int(\partial_t u)\,v\,d\mu_{d,T}.
$$

## Why it matters

It shows that the classical tests satisfy the time integration by parts that defines
[[Cylinder-Weak-Derivatives|weak time derivatives]], so they give elements of the
[[Cylinder-Sobolev-Space]].

## Proof idea

Fibres of a $C^1$ function are absolutely continuous, and all values and derivatives are
bounded on the compact cylinder, so every integrability hypothesis of
[[Cylinder-AC-Holder-Time-Green]] holds with $p=1$, $q=\infty$.

## Fidelity

Brezis, Corollary 8.10, printed p. 215, equation (11), integrated in space. No extra
hypotheses are needed. For $T=0$ every term vanishes.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderGreen`

**Lean:** `AnalysisBase.Sobolev.CylinderGreen.green_c1`, in `AnalysisBase.Sobolev.CylinderGreen`

```lean
AnalysisBase.Sobolev.CylinderGreen.green_c1 {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
  (u v : AnalysisBase.Sobolev.Cylinder.C1PeriodicTest d) :
  ∫ (z : ℝ × UnitAddTorus (Fin d)),
      u.toCylinder z * v.timeDeriv z ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T =
    ∫ (x : UnitAddTorus (Fin d)),
          u.toCylinder (T, x) * v.toCylinder (T, x) ∂AnalysisBase.Domains.torusMeasure d -
        ∫ (x : UnitAddTorus (Fin d)),
          u.toCylinder (0, x) * v.toCylinder (0, x) ∂AnalysisBase.Domains.torusMeasure d -
      ∫ (z : ℝ × UnitAddTorus (Fin d)),
        u.timeDeriv z * v.toCylinder z ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T
```

**Proof record:** [[Cylinder-Classical-Time-Green.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Test-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
