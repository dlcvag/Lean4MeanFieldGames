---
type: "definition"
title: "Marginal maps on the Wasserstein space of a product"
summary: "The two projections of the 2-Wasserstein space of E x F to those of E and F, as pushforward by the coordinate maps."
tags: ["analysis", "optimal-transport", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Transport.marginalFst", "AnalysisBase.Transport.marginalSnd", "AnalysisBase.Transport.lipschitzWith_ofLp_fst", "AnalysisBase.Transport.lipschitzWith_ofLp_snd"]
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $E$, $F$ be complete separable normed spaces, and give $E\times F$ the Euclidean norm $\|(x,y)\|^2=\|x\|^2+\|y\|^2$. Write $\mathcal P_2(\cdot)$ for the Borel probability measures with finite second moment. The marginal maps $\mathcal P_2(E\times F)\to\mathcal P_2(E)$ and $\mathcal P_2(E\times F)\to\mathcal P_2(F)$ send a law to its pushforward by the coordinate projection $(x,y)\mapsto x$, respectively $(x,y)\mapsto y$.

## Why it matters

These recover the state and control laws from a joint law of $(X,Y)$ ([[Law-Of-L2-Random-Variable]]); [[L2-Law-Wasserstein-Stability]] shows they are $1$-Lipschitz and compatible with joint laws.

## Behaviour

In Lean they are `marginalFst` and `marginalSnd`, TauCeti's `WassersteinSpace.map` for the coordinate projection, which is measurable and $1$-Lipschitz for the Euclidean norm (`lipschitzWith_ofLp_fst`, `lipschitzWith_ofLp_snd`), on `WassersteinSpace 2 (WithLp 2 (E × F))`.

## Fidelity

No printed source states it; it is the standard marginal. A project definition. The hypotheses of completeness and second countability are those that make $\mathcal P_2$ a metric space in TauCeti.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Transport.marginalFst`, in `AnalysisBase.Spec.Transport.Law`

```lean
AnalysisBase.Transport.marginalFst.{u_1, u_2} {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [MeasurableSpace F] :
  TauCeti.WassersteinSpace 2 (WithLp 2 (E × F)) → TauCeti.WassersteinSpace 2 E
```

## Lean dependencies

None with notes.
<!-- generated:end -->
