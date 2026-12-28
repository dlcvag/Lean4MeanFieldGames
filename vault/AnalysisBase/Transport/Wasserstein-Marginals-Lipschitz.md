---
type: "theorem"
title: "The marginal maps on the Wasserstein space are 1-Lipschitz"
summary: "The two projections P2(E x F) to P2(E) and P2(F) do not increase the Wasserstein distance."
tags: ["analysis", "optimal-transport", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Transport.lipschitzWith_marginalFst", "AnalysisBase.Transport.lipschitzWith_marginalSnd", "AnalysisBase.Transport.marginalFst_pairLaw", "AnalysisBase.Transport.marginalSnd_pairLaw"]
challenge: "Challenges.AnalysisBase.Transport.LawOfL2"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

For complete separable normed spaces $E$, $F$ with $E\times F$ carrying the Euclidean norm, the maps $\mathcal P_2(E\times F)\to\mathcal P_2(E)$ and $\to\mathcal P_2(F)$ of [[Wasserstein-Marginal-Maps]] are $1$-Lipschitz for $W_2$. Moreover the marginals of the joint law $\mathcal L(X,Y)$ of [[Law-Of-L2-Random-Variable]] are $\mathcal L(X)$ and $\mathcal L(Y)$.

## Why it matters

It lets a joint state and control law be compared through its state or control marginal, and is used with [[L2-Law-Wasserstein-Stability]] to estimate laws of state processes.

## Proof idea

A coordinate projection is a measurable $1$-Lipschitz map for the Euclidean norm, and TauCeti shows that pushforward by a $K$-Lipschitz map is $K$-Lipschitz on the Wasserstein space. The identity for joint laws is `Measure.map_map`.

## Fidelity

No printed source states it; it is the standard fact (Villani 2009, Chapter 6 gives the general pushforward estimate), so a project lemma. No hypothesis on the laws is needed beyond membership of $\mathcal P_2$, which is built into the type.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Transport.LawOfL2`

**Lean:** `AnalysisBase.Transport.lipschitzWith_marginalFst`, in `AnalysisBase.Transport.LawOfL2`

```lean
AnalysisBase.Transport.lipschitzWith_marginalFst.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace E] [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F] [CompleteSpace F] : LipschitzWith 1 AnalysisBase.Transport.marginalFst
```

**Proof record:** [[Wasserstein-Marginals-Lipschitz.proof]]

## Lean dependencies

- [[Law-Of-L2-Random-Variable]]
- [[Wasserstein-Marginal-Maps]]
<!-- generated:end -->
