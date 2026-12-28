---
type: "theorem"
title: "Measurable Euclidean Caratheodory composition"
summary: "Almost-everywhere Caratheodory hypotheses give measurable vector-valued compositions."
tags: ["analysis", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.aestronglyMeasurable_nemytskii_euclidean"]
challenge: "Challenges.AnalysisBase.Lp.CaratheodoryComposition"
task: "AESTRONGLYMEASURABLE-NEMYTSKII-EUCLIDEAN"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["codex"]
review: "agent"
---

## Statement

Let $(\Omega,\mu)$ be any measure space, let $P$ be any topological space, and let
$d\in\mathbb N$. Let $F:\Omega\times P\to\mathbb R^d$, with the Euclidean topology
on $\mathbb R^d$. Suppose $z\mapsto F(z,v)$ is almost everywhere strongly measurable
for every $v\in P$, and $F(z,\cdot)$ is continuous for almost every $z$.
If $u:\Omega\to P$ is almost everywhere strongly measurable, then
$z\mapsto F(z,u(z))$ is almost everywhere strongly measurable. No finiteness
assumption on $\mu$ or separability assumption on the whole space $P$ is imposed.

## Why it matters

It gives measurable nonlinear vector fields such as the composed momentum gradient,
with $P=\mathbb R^d\times[0,\infty)$ in the paper application. See
[[AestronglyMeasurable-Gradient-Sections]].

## Proof idea

Apply the existing scalar Caratheodory composition argument to each Euclidean
coordinate and assemble the resulting measurable coordinates. Strong measurability
of $u$ supplies the simple-function approximation needed for composition.

## Fidelity

This is a project lemma: no source prints this statement. The source named below is cited only for the context in which the result is used, and it does not state the result.

Source: Gomes–Üçer, `main.tex`, lines 1477–1497, as recorded in
`GU_EARLY_PLAN.md`, section 5, deliverable M3. This is a vector-valued adapter for the
existing scalar theorem underlying [[Nemytskii-Lp]], not a new assumption on the paper's
Hamiltonian. The formal parameter space is an arbitrary topological space, and the
base measure is arbitrary, exactly as in the planned signature. The plan supplies no
book reference or book line numbers for this deliverable.

Lean declaration: `AnalysisBase.Lp.aestronglyMeasurable_nemytskii_euclidean` in
`AnalysisBase.Lp.CaratheodoryComposition`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.CaratheodoryComposition`

**Lean:** `AnalysisBase.Lp.aestronglyMeasurable_nemytskii_euclidean`, in `AnalysisBase.Lp.CaratheodoryComposition`

```lean
AnalysisBase.Lp.aestronglyMeasurable_nemytskii_euclidean.{u_1, u_2} {Ω : Type u_1} {P : Type u_2}
  [MeasurableSpace Ω] [TopologicalSpace P] {μ : MeasureTheory.Measure Ω} {d : ℕ}
  {F : Ω → P → EuclideanSpace ℝ (Fin d)}
  (hmeas : ∀ (v : P), MeasureTheory.AEStronglyMeasurable (fun z => F z v) μ)
  (hcont : ∀ᵐ (z : Ω) ∂μ, Continuous (F z)) {u : Ω → P}
  (hu : MeasureTheory.AEStronglyMeasurable u μ) :
  MeasureTheory.AEStronglyMeasurable (fun z => F z (u z)) μ
```

**Proof record:** [[AestronglyMeasurable-Nemytskii-Euclidean.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
