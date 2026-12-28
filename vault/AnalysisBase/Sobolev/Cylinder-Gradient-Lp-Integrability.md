---
type: "theorem"
title: "The spatial gradient of a cylinder Sobolev function is in Lp"
summary: "The weak spatial derivative coordinates of a cylinder Sobolev function form a Euclidean vector field in Lp."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.memLp_cylinder_gradient"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderTransport"
task: "CYLINDER-GRADIENT-LP-INTEGRABILITY"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$, $T\in\mathbb R$, and $1\le p\le\infty$. Let $u$ belong to the [[Cylinder-Sobolev-Space]] for the [[Cylinder-Measure]] $\mu_{d,T}$, and let $g_1,\dots,g_d$ be (representatives of) its weak spatial derivative coordinates. Then the vector field
$$
z\mapsto (g_1(z),\dots,g_d(z))\in\mathbb R^d,
$$
with $\mathbb R^d$ carrying its Euclidean norm, belongs to $L^p(\mu_{d,T};\mathbb R^d)$: it is almost everywhere strongly measurable and has finite $L^p$ norm.

## Why it matters

The operator in equation `defA` of Gomes–Üçer (2026) uses the spatial gradient as a vector, and line 1472 uses $D\upsilon\in L^\gamma(Q)$. This turns the coordinatewise graph into that vector statement, for every graph exponent.

## Proof idea

Each coordinate is an element of a native $L^p$ space, hence in $L^p$. Mathlib assembles finitely many $L^p$ coordinates into an $L^p$ function with values in the Euclidean space.

## Fidelity

Source: Gomes–Üçer (2026), equation `defA`, `main.tex` lines 1461–1466, and line 1472. The paper uses only $\gamma=\alpha\beta'$; the statement holds for every $1\le p\le\infty$. The value and time-derivative coordinates are omitted. The vector field carries the Euclidean norm; no equality with the graph's maximum norm is claimed. No classical derivative of a function on the torus is used.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderTransport`

**Lean:** `AnalysisBase.Sobolev.memLp_cylinder_gradient`, in `AnalysisBase.Sobolev.CylinderTransport`

```lean
AnalysisBase.Sobolev.memLp_cylinder_gradient {d : ℕ} {T : ℝ} {p : ENNReal} [Fact (1 ≤ p)]
  (u : AnalysisBase.Sobolev.Cylinder.SobolevGraph d T p) :
  MeasureTheory.MemLp (fun z => WithLp.toLp 2 fun i => ↑↑(↑u (some (some i))) z) p
    (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T)
```

**Proof record:** [[Cylinder-Gradient-Lp-Integrability.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Sobolev-Space]]
<!-- generated:end -->
