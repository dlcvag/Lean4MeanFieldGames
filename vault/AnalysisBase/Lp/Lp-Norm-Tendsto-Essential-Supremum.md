---
type: "theorem"
title: "The $L^p$ norms tend to the essential supremum"
summary: "On a finite measure space, the Lp norm of a measurable function tends to its L∞ norm as p tends to infinity."
tags: ["analysis", "lp-spaces", "interface", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.tendsto_eLpNorm_atTop"]
challenge: "Challenges.AnalysisBase.Lp.ExponentTop"
sources: []
authored_by: ["claude"]
---

## Statement

Let $(X, \mu)$ be a measure space with $\mu(X) < \infty$, let $F$ be a normed commutative additive
group, and let $f : X \to F$ be almost everywhere strongly measurable. Then, in $[0, \infty]$,
$$
\lim_{p \to \infty} \Vert f \Vert_{L^p(\mu)} = \Vert f \Vert_{L^\infty(\mu)},
$$
where $p$ runs over the nonnegative real numbers and $\Vert f \Vert_{L^\infty(\mu)}$ is the
essential supremum of $\Vert f \Vert$. Both sides may be infinite: no integrability of $f$ is
assumed. The value at $p = 0$, which Lean sets to $0$, plays no part in the limit.

## Why it matters

It turns bounds in $L^p$ that are uniform in $p$ into bounds in $L^\infty$.

## Proof idea

Chebyshev's inequality on a set of positive measure where $\Vert f \Vert$ is close to its essential
supremum gives the lower bound on the limit inferior. The inequality
$\Vert f \Vert_{L^p} \le \Vert f \Vert_{L^\infty} \, \mu(X)^{1/p}$ gives the upper bound.

## Fidelity

This is a restatement through the interface layer: `AnalysisBase.Lp.tendsto_eLpNorm_atTop`, in
`AnalysisBase.Lp.ExponentTop`, is proved by TauCeti's `TauCeti.tendsto_eLpNorm_atTop`, reached
through `AnalysisBase.Interface.LpExponentTop`, from TauCeti at revision `1f9b4414105d86e487a4ac4c3d3397076a44d0d2` (file
`TauCeti/MeasureTheory/Function/Lp/TendstoExponentTop.lean`). TauCeti's theorem takes values in a
topological space with a continuous extended norm; here they are in a normed group.

The finite-measure hypothesis is needed: for $f = 1$ on $\mathbb{R}$ with Lebesgue measure, every
finite-exponent norm is infinite and the essential supremum is $1$.

No source is transcribed; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.ExponentTop`

**Lean:** `AnalysisBase.Lp.tendsto_eLpNorm_atTop`, in `AnalysisBase.Lp.ExponentTop`

```lean
AnalysisBase.Lp.tendsto_eLpNorm_atTop.{u_1, u_2} {α : Type u_1} {F : Type u_2} [MeasurableSpace α]
  [NormedAddCommGroup F] {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ] {f : α → F}
  (hf : MeasureTheory.AEStronglyMeasurable f μ) :
  Filter.Tendsto (fun p => MeasureTheory.eLpNorm f (↑p) μ) Filter.atTop
    (nhds (MeasureTheory.eLpNorm f ⊤ μ))
```

**Proof record:** [[Lp-Norm-Tendsto-Essential-Supremum.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
