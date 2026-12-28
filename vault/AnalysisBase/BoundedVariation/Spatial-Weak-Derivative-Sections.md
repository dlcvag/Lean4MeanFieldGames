---
type: "theorem"
title: "Spatial weak derivatives restrict to almost every time section"
summary: "If a cylinder function has integrable weak spatial derivatives, almost every time section is in W^{1,1} of the torus, with one exceptional null set for all tests and coordinates."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.spatial_weakDeriv_sections"]
challenge: "Challenges.AnalysisBase.BoundedVariation.Sectional"
task: "SPATIAL-WEAK-DERIVATIVE-SECTIONS"
sources: ["evansgariepy"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$ and $T\in\mathbb R$. Let $u:\mathbb R\times\mathbb T^d\to\mathbb R$ and $g:\mathbb R\times\mathbb T^d\to\mathbb R^d$ be integrable for the [[Cylinder-Measure]] $\mu_{d,T}$, and suppose that for every $i$, $g_i$ is the weak spatial derivative of $u$ in the $i$th coordinate, in the sense of [[Cylinder-Weak-Derivatives]]. Then for almost every $t\in(0,T)$, the sections $u(t,\cdot)$ and $g(t,\cdot)$ are integrable for normalized Haar measure from [[Torus-Measure]], and for every $i$, $g_i(t,\cdot)$ is the weak derivative of $u(t,\cdot)$ in the $i$th coordinate, in the sense of [[Torus-Weak-Derivative]].

## Why it matters

It reduces spatial regularity on the cylinder to $W^{1,1}$ regularity of time sections, one half of the sectional description of anisotropic BV functions.

## Proof idea

Testing with separated functions $a(t)\varphi(x)$ and Fubini gives each fixed-test identity for almost every $t$. The residuals are continuous linear functionals on the separable space $L^1\times L^1$, so a countable subcover of the open sets where they are nonzero gives a single null set for all tests; a finite intersection handles the coordinates.

## Fidelity

Periodic grouped-variable adaptation of the Fubini and test-density argument of Evans–Gariepy (1992), §4.9.2, Theorem 2, pp. 164–165, which concerns absolutely continuous coordinate lines rather than torus sections. The exceptional null set is common to every coordinate and every test, so this gives $W^{1,1}$ sections and not only one identity per fixed test. Integrability of the vector section is included.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.Sectional`

**Lean:** `AnalysisBase.BoundedVariation.spatial_weakDeriv_sections`, in `AnalysisBase.BoundedVariation.Sectional`

```lean
AnalysisBase.BoundedVariation.spatial_weakDeriv_sections {d : ℕ} {T : ℝ}
  {u : ℝ × UnitAddTorus (Fin d) → ℝ} {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
  (hu : MeasureTheory.Integrable u (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hg : MeasureTheory.Integrable g (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hspace :
    ∀ (i : Fin d), AnalysisBase.Sobolev.Cylinder.HasWeakSpaceDeriv i u fun z => (g z).ofLp i) :
  ∀ᵐ (t : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioo 0 T),
    MeasureTheory.Integrable (fun x => u (t, x)) (AnalysisBase.Domains.torusMeasure d) ∧
      MeasureTheory.Integrable (fun x => g (t, x)) (AnalysisBase.Domains.torusMeasure d) ∧
        ∀ (i : Fin d),
          AnalysisBase.Domains.HasWeakDeriv i (fun x => u (t, x)) fun x => (g (t, x)).ofLp i
```

**Proof record:** [[Spatial-Weak-Derivative-Sections.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Weak-Derivatives]]
- [[Torus-Measure]]
- [[Torus-Weak-Derivative]]
<!-- generated:end -->
