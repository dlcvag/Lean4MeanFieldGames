---
type: "definition"
title: "Rich probability space"
summary: "A probability space is rich if it carries a measurable random variable with the uniform law on the unit interval."
tags: ["analysis", "probability", "optimal-transport", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Transport.IsRichSpace"]
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

A measure space $(\Omega,P)$ is *rich* if there is a measurable $\Gamma:\Omega\to\mathbb R$ whose law is Lebesgue measure restricted to $[0,1]$, that is $P\circ\Gamma^{-1}=\mathrm{Leb}|_{[0,1]}$. It is used with $P$ a probability measure.

## Why it matters

A rich space can realize every law, and every optimal coupling, by random variables ([[Law-Realization-On-Rich-Space]], [[Optimal-Coupling-Realization-On-Rich-Space]]). Mean field games of controls are posed on such spaces so that a law-dependent condition on $\mathcal P_2$ can be tested on $L^2$ random variables.

## Fidelity

In Lean this is `IsRichSpace P`. No printed source defines it under this name; it is the standard hypothesis that the probability space is atomless and large enough (a standard Borel atomless space is rich). A project definition. The measure $\mathrm{Leb}|_{[0,1]}$ is a probability measure, so $P$ is forced to have total mass $1$; `IsRichSpace` does not assume `IsProbabilityMeasure` itself, and the theorems about it assume it separately.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Transport.IsRichSpace`, in `AnalysisBase.Spec.Transport.RichSpace`

```lean
AnalysisBase.Transport.IsRichSpace.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  (P : MeasureTheory.Measure Ω) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
