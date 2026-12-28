---
type: "definition"
title: "Law of a square-integrable random variable in the Wasserstein space"
summary: "The law of an L² random variable, of an element of L², and of a pair, as points of the 2-Wasserstein space, with total versions that default to the Dirac mass at 0."
tags: ["analysis", "optimal-transport", "probability", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Transport.lawOfFun", "AnalysisBase.Transport.lawOfLp", "AnalysisBase.Transport.pairLaw", "AnalysisBase.Transport.diracZeroLaw", "AnalysisBase.Transport.safeLaw", "AnalysisBase.Transport.safePairLaw", "AnalysisBase.Transport.memLp_toLp_pair"]
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a probability space and $E$, $F$ normed spaces with their Borel $\sigma$-algebras, $F$ second countable. Write $\mathcal P_2(E)$ for the set of Borel probability measures on $E$ with finite second moment, as a subtype of the probability measures.

For $X\in L^2(P;E)$ the law $\mathcal L(X)=P\circ X^{-1}$ is a point of $\mathcal P_2(E)$, with underlying measure the pushforward of $P$ by $X$. For $\theta\in L^2(P;E)$ the law $\mathcal L(\theta)$ is that of any representative of $\theta$. For $X\in L^2(P;E)$ and $Y\in L^2(P;F)$ the joint law $\mathcal L(X,Y)$ is a point of $\mathcal P_2(E\times F)$, where the product carries the Euclidean norm $\|(x,y)\|^2=\|x\|^2+\|y\|^2$.

The total laws equal $\mathcal L(X)$, respectively $\mathcal L(X,Y)$, when every argument is in $L^2(P)$, and otherwise the Dirac mass at $0$.

## Why it matters

These are the lifts from random variables to measures used by every statement about mean field games in the Lions (Wasserstein) formulation. The total versions make a law-dependent coefficient usable on arbitrary processes, with no integrability proofs at each use. The stability bounds are in [[L2-Law-Wasserstein-Stability]] and the marginals in [[Wasserstein-Marginal-Maps]].

## Behaviour

In Lean, `lawOfFun P X hX` is $\mathcal L(X)$ with `hX : MemLp X 2 P`, `lawOfLp P θ` the law of $\theta$, `pairLaw P X Y hX hY` the joint law, and `safeLaw`, `safePairLaw` the total versions, with fallback `diracZeroLaw`; $\mathcal P_2(E)$ is TauCeti's `WassersteinSpace 2 E`. `memLp_toLp_pair` shows that a pair of $L^2$ variables is $L^2$ for the Euclidean norm, which is what makes `pairLaw` defined. `lawOfFun_toMeasure` identifies the underlying measure with `P.map X`; `lawOfFun_congr_ae` shows the law depends only on the a.e. class; `safeLaw_eq` and `safePairLaw_eq` show the total versions agree with the laws on $L^2$.

## Fidelity

No printed source states these definitions as such; they are the standard lift of an $L^2$ random variable to its law ([[L2-Law-Wasserstein-Stability]] says which facts are used). A project definition. The law is built by choice from TauCeti's proof that the pushforward of a probability measure by an $L^2$ map has finite second moment, so it is always a probability measure on $E$ with finite second moment, never a default. The Dirac mass at $0$ is only a fallback off $L^2$, chosen because it lies in $\mathcal P_2(E)$ for every $E$; any other fixed element would do, and no result depends on it.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Transport.lawOfFun`, in `AnalysisBase.Spec.Transport.Law`

```lean
AnalysisBase.Transport.lawOfFun.{u_1, u_2} {Ω : Type u_1} {E : Type u_2} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] (P : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] (X : Ω → E) (hX : MeasureTheory.MemLp X 2 P) :
  TauCeti.WassersteinSpace 2 E
```

## Lean dependencies

None with notes.
<!-- generated:end -->
