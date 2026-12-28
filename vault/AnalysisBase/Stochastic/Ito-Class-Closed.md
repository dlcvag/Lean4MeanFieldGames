---
type: "theorem"
title: "V(S, T) is closed and contains the elementary processes"
summary: "The class V(S, T) of jointly measurable adapted processes is a closed subspace of L²(dt ⊗ P) on [S, T] × Ω, and the closure of the elementary processes is contained in it, for every measure P and filtration."
tags: ["analysis", "stochastic", "ito-integral", "oksendal", "project-lemma"]
aliases: ["V(S,T) is closed", "elementary processes lie in V(S,T)"]
lean: ["AnalysisBase.Stochastic.isClosed_itoClass", "AnalysisBase.Stochastic.elementaryClosure_le_itoClass"]
challenge: "Challenges.AnalysisBase.Stochastic.ItoClass"
task: "OKSENDAL-ITO-CLASS-CLOSED"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, and let $0\le S\le T$.

1. The class $\mathcal V(S,T)$ of [[Ito-Class]] is closed in $L^2(dt\otimes P)$ on $[S,T]\times\Omega$.
2. The closure of the elementary processes ([[Elementary-Processes]]) in $L^2(dt\otimes P)$ is contained in $\mathcal V(S,T)$.

## Why it matters

Øksendal calls a function elementary only if it lies in $\mathcal V$, and his Steps 1–3 approximate every $f\in\mathcal V(S,T)$ by elementary functions. Item 2 is the inclusion that makes the domain of the Itô integral ([[Ito-Integral]]) a part of $\mathcal V(S,T)$, and the density of Steps 1–3 is the reverse inclusion.

## Proof idea

For item 1, a sequence converging in $L^2$ has a subsequence $(n_k)$ that converges almost everywhere (convergence in measure, Mathlib's `TendstoInMeasure.exists_seq_tendsto_ae`). Take jointly measurable adapted representatives $f_n$ and let $f(t,\omega)$ be $\lim_k f_{n_k}(t,\omega)$ at every point where the limit exists, and a fixed value elsewhere (Lean's `limUnder`). Then $f$ is jointly measurable, and each section $f(t,\cdot)$ is $\mathcal F_t$-measurable because it is built from the $\mathcal F_t$-measurable $f_{n_k}(t,\cdot)$ in the same way (Mathlib's `StronglyMeasurable.limUnder`, applied once with the product $\sigma$-algebra and once with $\mathcal F_t$). The representative is defined at every point, not only almost everywhere, because the filtration is not completed. It represents the limit, since the representatives converge to it almost everywhere. For item 2, the process $e(\omega)\mathbf 1_{[a,b)}(t)$ of a generator is jointly measurable, and it is adapted because it vanishes for $t\notin[a,b)$ and $e$ is $\mathcal F_a$-measurable, so $\mathcal F_t$-measurable, for $t\ge a$. A subspace that contains the generators and is closed contains the closure of their span.

## Fidelity

Øksendal (6th edition), Definition 3.1.4, printed p. 25, defines $\mathcal V(S,T)$, and (3.1.9) on p. 26 gives the form of its elementary members, $\varphi(t,\omega)=\sum_j e_j(\omega)\cdot\mathcal X_{[t_j,t_{j+1})}(t)$. That $\mathcal V(S,T)$ is closed is not stated in the book. It is used implicitly when an element of $\mathcal V$ is reached as a limit in Steps 1–3.

Neither item needs a hypothesis on $P$ or on a Brownian motion. When $P$ is not finite, the class of a generator may be $0$ by the conventions of [[Elementary-Processes]], and item 2 still holds.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.ItoClass`

**Lean:** `AnalysisBase.Stochastic.isClosed_itoClass`, in `AnalysisBase.Stochastic.ItoClass`

```lean
AnalysisBase.Stochastic.isClosed_itoClass.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  (ℱ : MeasureTheory.Filtration NNReal mΩ) (P : MeasureTheory.Measure Ω) (S T : NNReal) :
  IsClosed ↑(AnalysisBase.Stochastic.itoClass ℱ P S T)
```

**Proof record:** [[Ito-Class-Closed.proof]]

## Lean dependencies

- [[Elementary-Processes]]
- [[Ito-Class]]
<!-- generated:end -->
