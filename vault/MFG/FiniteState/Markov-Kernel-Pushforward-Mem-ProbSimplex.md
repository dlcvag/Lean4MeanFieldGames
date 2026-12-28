---
type: "theorem"
title: "Simplex invariance under discrete-time Markov kernels"
summary: "Pushing forward a distribution in the probability simplex by a discrete-time Markov kernel stays in the probability simplex."
tags: ["mfg", "finite-state", "markov", "discrete-time", "project-lemma"]
aliases: []
lean: ["MFG.FiniteState.markovKernel_pushforward_mem_probSimplex"]
challenge: "Challenges.MFG.FiniteState.Kolmogorov"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type, let $P : \iota \to \iota \to \mathbb{R}$ be a [[Discrete-Time-Markov-Kernel|discrete-time Markov kernel]], and let $m$ belong to the [[Finite-State-Probability-Simplex|finite-state probability simplex]] $\Delta(\iota)$. Then the pushforward distribution $j \mapsto \sum_{i \in \iota} m_i P_{ij}$ belongs to $\Delta(\iota)$.

## Why it matters

This guarantees by induction that the forward distribution trajectory in a discrete-time finite-state mean-field game stays in $\Delta(\iota)$ at every time step $k \le N$, which is needed to apply monotonicity of $F_k$ and $u_N$ on $\Delta(\iota)$ in the discrete-time uniqueness theorem.

## Proof idea

Each entry $\sum_{i \in \iota} m_i P_{ij}$ is a sum of products of nonnegative numbers. Summing over $j \in \iota$ and exchanging the finite sums gives $\sum_{i \in \iota} m_i \sum_{j \in \iota} P_{ij} = \sum_{i \in \iota} m_i \cdot 1 = 1$.

## Fidelity

The setting is that of Gomes, Mohr and Souza (2010) (context only; that paper is not in the project's literature, so nothing in it has been checked). It is an elementary fact: a Markov kernel maps a probability vector to a probability vector. No source prints this result; it is a project lemma.

Vacuity check: clean finite-sum statement with satisfiable hypotheses on any nonempty finite type $\iota$. No derivative, integral, or division appears. Omitted from challenges because `MFG.FiniteState.IsMarkovKernel` and `MFG.FiniteState.ProbSimplex` currently reside in `lean/MFG/FiniteState/Basic.lean` outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.FiniteState.Kolmogorov`

**Lean:** `MFG.FiniteState.markovKernel_pushforward_mem_probSimplex`, in `MFG.FiniteState.Kolmogorov`

```lean
MFG.FiniteState.markovKernel_pushforward_mem_probSimplex.{u_1} {ι : Type u_1} [Fintype ι]
  {P : ι → ι → ℝ} (hP : MFG.FiniteState.IsMarkovKernel P) {m : ι → ℝ}
  (hm : m ∈ MFG.FiniteState.ProbSimplex ι) :
  (fun j => ∑ i, m i * P i j) ∈ MFG.FiniteState.ProbSimplex ι
```

**Proof record:** [[Markov-Kernel-Pushforward-Mem-ProbSimplex.proof]]

## Lean dependencies

- [[Discrete-Time-Markov-Kernel]]
- [[Finite-State-Probability-Simplex]]
<!-- generated:end -->
