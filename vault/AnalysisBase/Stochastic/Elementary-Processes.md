---
type: "definition"
title: "Elementary processes and their Itô integral"
summary: "Elementary processes on [S, T]: finite linear combinations of e(ω)·1_[a,b)(t) with S ≤ a ≤ b ≤ T and e bounded and ℱ_a-measurable, as classes in L²(dt ⊗ P); their integral Σ e (B_b − B_a) in L²(P); and the closure of the elementary processes."
tags: ["analysis", "stochastic", "ito-integral", "oksendal"]
aliases: ["elementary functions", "simple processes", "Oksendal (3.1.9)", "Oksendal (3.1.10)"]
lean: ["AnalysisBase.Stochastic.ElementaryGen", "AnalysisBase.Stochastic.ElementaryGen.mk", "AnalysisBase.Stochastic.ElementaryGen.a", "AnalysisBase.Stochastic.ElementaryGen.b", "AnalysisBase.Stochastic.ElementaryGen.e", "AnalysisBase.Stochastic.ElementaryGen.le_a", "AnalysisBase.Stochastic.ElementaryGen.a_le_b", "AnalysisBase.Stochastic.ElementaryGen.b_le", "AnalysisBase.Stochastic.ElementaryGen.measurable_e", "AnalysisBase.Stochastic.ElementaryGen.bounded_e", "AnalysisBase.Stochastic.ElementaryGen.process", "AnalysisBase.Stochastic.ElementaryGen.toLp", "AnalysisBase.Stochastic.ElementaryGen.integral", "AnalysisBase.Stochastic.elementaryEmbedding", "AnalysisBase.Stochastic.elementaryIntegral", "AnalysisBase.Stochastic.elementaryClosure"]
task: ""
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, $B$ a real process, and $0\le S\le T$.

A *generator* on $[S,T]$ is a triple $(a,b,e)$ with $S\le a\le b\le T$ and $e:\Omega\to\mathbb R$ bounded and $\mathcal F_a$-measurable. Its process is $e(\omega)\,\mathbf 1_{[a,b)}(t)$, with its class in $L^2(dt\otimes P)$ on $[S,T]\times\Omega$, and its integral is
$$
\int_S^T e\,\mathbf 1_{[a,b)}\,dB = e\,(B_b-B_a)\in L^2(P).
$$
Each is decided for the generator alone: the class is $0$ when $e\,\mathbf 1_{[a,b)}$ is not square integrable for $dt\otimes P$, and the integral is $0$ when $e\,(B_b-B_a)$ is not square integrable for $P$. Neither happens when $P$ is finite and $B$ is a Brownian motion.

An *elementary process* is given by a finite linear combination $\sum_k c_k g_k$ of generators $g_k=(a_k,b_k,e_k)$, that is, a finitely supported function from generators to $\mathbb R$. The *elementary embedding* sends it to $\sum_k c_k\,[g_k]$ in $L^2(dt\otimes P)$, the combination of the classes of its generators, and the *elementary integral* to $\sum_k c_k\int_S^Tg_k\,dB$ in $L^2(P)$, the combination of their integrals. Both maps are linear, and they are maps on formal combinations of generators. When every $g_k$ is square integrable and has a square integrable integral, in particular when $P$ is finite and $B$ is a Brownian motion, these are the class of the process $\sum_k c_k\,e_k(\omega)\mathbf 1_{[a_k,b_k)}(t)$ and the class of $\sum_k c_k\,e_k(B_{b_k}-B_{a_k})$. Otherwise they need not be: a generator that is not square integrable contributes $0$, even when it cancels in the sum. The *closure of the elementary processes* is the closure in $L^2(dt\otimes P)$ of the range of the elementary embedding.

Here $dt$ on $[S,T]$ is Lebesgue measure on $[S,T]$ as a measure on the time axis, and $L^2(dt\otimes P)$ is the space of [[Ito-Class]], which is the zero space when $P$ is not s-finite.

## Why it matters

These are the first two steps of Øksendal's construction of the Itô integral ([[Ito-Integral]]): the integral of elementary processes, (3.1.10), is an isometry (Lemma 3.1.5), so it extends continuously to the closure of the elementary processes, which Steps 1–3 identify with $V(S,T)$ ([[Ito-Class]]).

## Behaviour

In Lean, a generator is `ElementaryGen ℱ S T`, with `ElementaryGen.process`, `ElementaryGen.toLp` and `ElementaryGen.integral`; an elementary process is an element of `ElementaryGen ℱ S T →₀ ℝ`, sent to `L²(dt ⊗ P)` by `elementaryEmbedding ℱ P S T` and to its integral by `elementaryIntegral B ℱ P S T`; the closure is `elementaryClosure ℱ P S T`.

That the elementary integral is an isometry for a Brownian motion for the filtration ([[Filtered-Brownian-Motion]]) and a finite $P$, Øksendal's Lemma 3.1.5, is proved in [[Elementary-Ito-Isometry]]. It also shows that the integral depends only on the class of the elementary process, not on how it is written as a combination of generators. That the closure lies in $V(S,T)$ is proved in [[Ito-Class-Closed]], and that it equals $V(S,T)$ when $P$ is finite in [[Elementary-Processes-Dense]].

## Fidelity

Øksendal (6th edition), p. 26: $\phi\in V$ is elementary if $\phi(t,\omega)=\sum_j e_j(\omega)\,\mathcal X_{[t_j,t_{j+1})}(t)$ (3.1.9), each $e_j$ then being $\mathcal F_{t_j}$-measurable, and $\int_S^T\phi\,dB=\sum_{j\ge0}e_j(B_{t_{j+1}}-B_{t_j})$ (3.1.10); Lemma 3.1.5 takes $\phi$ bounded. Differences, all deliberate and to be confirmed by the owner with the design of the Itô integral (`handoffs/OKSENDAL.md`):

- An elementary process is a finite linear combination of generators, with possibly overlapping intervals, instead of a sum over the intervals of one partition. The two give the same processes: a combination of generators is a sum over the partition made by all their end points, with coefficients that are finite sums of bounded $\mathcal F_{t_j}$-measurable functions, and conversely each term $e_j\mathcal X_{[t_j,t_{j+1})}$ is a generator. The integral (3.1.10) is additive, so the integrals agree too.
- The coefficients are bounded, as in Lemma 3.1.5, which takes $\phi$ bounded; Øksendal's definition of elementary asks only $\phi\in V$. The closures are the same, by Øksendal's own Step 3.
- The intervals lie in $[S,T]$, as the partitions $S=t_0<\dots<t_n=T$ of p. 23 do.
- Elementary processes and their integrals are classes in $L^2$, as in [[Ito-Class]].
- The measure. Øksendal's $P$ is a probability measure and his $B$ a Brownian motion, and then every generator and every integral is square integrable, so the two maps send a combination to the class of its process and to the class of (3.1.10). Here $P$ is any measure and $B$ any real process, and each generator has its own junk value $0$, so in general the maps depend on how a process is written. On $\Omega=\mathbb N$ with the counting measure, $B_t=t$, $[S,T]=[0,1]$ and the generators $g_1,g_2,g_3$ on $[0,1)$ with $e_1=1$, $e_2=1-\mathbf 1_{\{0\}}$ and $e_3=\mathbf 1_{\{0\}}$, the combination $g_1-g_2$ has the same process as $g_3$, namely $\mathbf 1_{[0,1)}(t)\mathbf 1_{\{0\}}$, but $g_1$ and $g_2$ are not square integrable, so the embedding and the integral of $g_1-g_2$ are $0$, and those of $g_3$ are not. For $P$ not s-finite, $L^2(dt\otimes P)$ is the zero space ([[Ito-Class]]) and the embedding is $0$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Stochastic.ElementaryGen`, in `AnalysisBase.Spec.Stochastic.ItoIntegral`

```lean
AnalysisBase.Stochastic.ElementaryGen.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  (ℱ : MeasureTheory.Filtration NNReal mΩ) (S T : NNReal) : Type u_1
```

## Lean dependencies

- [[Ito-Class]]
<!-- generated:end -->
