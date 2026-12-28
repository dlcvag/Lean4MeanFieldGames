---
type: "theorem"
title: "Probability-simplex invariance for the finite-state Kolmogorov equation"
summary: "Solutions of the forward Kolmogorov ODE driven by Markov rate matrices stay in the probability simplex whenever the initial distribution does."
tags: ["mfg", "finite-state", "kolmogorov", "project-lemma"]
aliases: []
lean: ["MFG.FiniteState.kolmogorov_mem_probSimplex"]
challenge: "Challenges.MFG.FiniteState.Kolmogorov"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type, let $Q : \mathbb{R} \to \iota \to \iota \to \mathbb{R}$, let $m_0 : \iota \to \mathbb{R}$, let $T \in \mathbb{R}$ with $0 \le T$, and let $m : \mathbb{R} \to \iota \to \mathbb{R}$ be a [[Finite-State-Kolmogorov-Solution|finite-state Kolmogorov solution]] on $[0, T]$ with rate family $Q$ and initial data $m_0$. Suppose that $m_0$ belongs to the [[Finite-State-Probability-Simplex|finite-state probability simplex]] $\Delta(\iota)$ and that $Q(t)$ is a [[Markov-Transition-Rate-Matrix|Markov transition rate matrix]] for every $t \in [0, T]$. Then $m(t) \in \Delta(\iota)$ for every $t \in [0, T]$.

## Why it matters

This is the fundamental well-posedness invariant of the finite-state forward Kolmogorov equation: starting from a probability distribution, the evolving population stays a probability distribution throughout $[0, T]$.

## Proof idea

Combine [[Kolmogorov-Positivity-Preservation]] (to obtain $m_i(t) \ge 0$ for all $i \in \iota$) with [[Kolmogorov-Mass-Conservation]] (to obtain $\sum_{i \in \iota} m_i(t) = \sum_{i \in \iota} m_{0,i} = 1$).

## Fidelity

The setting is that of Gomes, Mohr and Souza (2013), arXiv:1203.3173v1, Section 2 (context only). In Section 2.1 (printed p. 4) the preprint asserts, without proof, that the evolution $\theta^\beta:[0,T]\to S^d$ determined by the Kolmogorov equation (1) stays in the simplex $S^d$; the statement and proof here are the project's own. Gomes, Pimentel and Voskanyan (2016), Section 4.1, Propositions 4.1 and 4.3, are the continuous-state analogues (context only). This statement does not assume componentwise nonnegativity of $m(t)$ a priori. No source prints this result; it is a project lemma.

Vacuity check: `0 ≤ T` ensures $[0, T]$ is nonempty; `IsKolmogorovSolution` uses `HasDerivWithinAt` on `Icc 0 T`. Satisfied by any constant simplex trajectory with $Q = 0$. No integral or division appears. Omitted from challenges because `MFG.FiniteState.ProbSimplex`, `MFG.FiniteState.IsKolmogorovSolution`, and `MFG.FiniteState.IsMarkovRateMatrix` currently reside in `lean/MFG/FiniteState/Basic.lean` outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.FiniteState.Kolmogorov`

**Lean:** `MFG.FiniteState.kolmogorov_mem_probSimplex`, in `MFG.FiniteState.Kolmogorov`

```lean
MFG.FiniteState.kolmogorov_mem_probSimplex.{u_1} {ι : Type u_1} [Fintype ι] {Q : ℝ → ι → ι → ℝ}
  {m₀ : ι → ℝ} {T : ℝ} {m : ℝ → ι → ℝ} (hT : 0 ≤ T) (hm₀ : m₀ ∈ MFG.FiniteState.ProbSimplex ι)
  (hSol : MFG.FiniteState.IsKolmogorovSolution Q m₀ T m)
  (hQ : ∀ t ∈ Set.Icc 0 T, MFG.FiniteState.IsMarkovRateMatrix (Q t)) {t : ℝ}
  (ht : t ∈ Set.Icc 0 T) : m t ∈ MFG.FiniteState.ProbSimplex ι
```

**Proof record:** [[Kolmogorov-ProbSimplex-Invariance.proof]]

## Lean dependencies

- [[Finite-State-Kolmogorov-Solution]]
- [[Finite-State-Probability-Simplex]]
- [[Markov-Transition-Rate-Matrix]]
<!-- generated:end -->
