---
type: "theorem"
title: "Weak generator identity for Markov rate matrices"
summary: "Pairing the forward Kolmogorov drift against a test vector equals the state-difference pairing against the generator."
tags: ["mfg", "finite-state", "markov", "project-lemma"]
aliases: []
lean: ["MFG.FiniteState.sum_mul_markovRateMatrix_eq_sum_stateDiff"]
challenge: "Challenges.MFG.FiniteState.Kolmogorov"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type, let $Q : \iota \to \iota \to \mathbb{R}$ be a [[Markov-Transition-Rate-Matrix|Markov transition rate matrix]], and let $m, \varphi : \iota \to \mathbb{R}$. Then
$$
\sum_{i \in \iota} \left(\sum_{j \in \iota} m_j Q_{ji}\right) \varphi_i
  = \sum_{j \in \iota} m_j \sum_{i \in \iota} Q_{ji} (\Delta_j \varphi)_i,
$$
where $\Delta_j \varphi$ is the [[Finite-State-Difference-Vector|finite-state difference vector]].

## Why it matters

This finite-state integration-by-parts identity converts the forward Kolmogorov operator acting on $m$ into the backward generator acting on $\Delta_j \varphi$. It is the algebraic engine behind continuous-time verification, Lasry–Lions duality, and total Hamiltonian conservation.

## Proof idea

For each $j \in \iota$, expanding $(\Delta_j \varphi)_i = \varphi_i - \varphi_j$ and using $\sum_{i \in \iota} Q_{ji} = 0$ removes the $\varphi_j$ term; exchanging the order of summation in the remaining double sum completes the identity.

## Fidelity

The setting is that of Gomes, Mohr and Souza (2013), arXiv:1203.3173v1, Section 2 (context only). The preprint does not print this identity. The nearest printed statements are the generator formula $A^\nu_i(\varphi)=\nu_{i\cdot}\cdot\Delta_i\varphi$ (Section 2.4, printed p. 5) and Dynkin's formula (10) (printed p. 7), of which the identity is the algebraic dual. It is also the finite-state counterpart of the adjoint transport identity in Gomes, Pimentel and Voskanyan (2016), Section 1.1.2, Proposition 1.2 (context only). The proof only uses the zero-row-sum clause of `IsMarkovRateMatrix Q`, while the theorem states the full hypothesis. No source prints this result; it is a project lemma.

Vacuity check: holds unconditionally for any Markov rate matrix $Q$ (e.g. $Q = 0$) and any vectors $m, \varphi$. No derivative, integral, or division appears. Omitted from challenges because `MFG.FiniteState.IsMarkovRateMatrix` and `MFG.FiniteState.stateDiff` currently reside in `lean/MFG/FiniteState/Basic.lean` outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.FiniteState.Kolmogorov`

**Lean:** `MFG.FiniteState.sum_mul_markovRateMatrix_eq_sum_stateDiff`, in `MFG.FiniteState.Kolmogorov`

```lean
MFG.FiniteState.sum_mul_markovRateMatrix_eq_sum_stateDiff.{u_1} {ι : Type u_1} [Fintype ι]
  {Q : ι → ι → ℝ} (hQ : MFG.FiniteState.IsMarkovRateMatrix Q) (m φ : ι → ℝ) :
  ∑ i, (∑ j, m j * Q j i) * φ i = ∑ j, m j * ∑ i, Q j i * MFG.FiniteState.stateDiff φ j i
```

**Proof record:** [[Markov-Rate-Matrix-Weak-Generator-Identity.proof]]

## Lean dependencies

- [[Finite-State-Difference-Vector]]
- [[Markov-Transition-Rate-Matrix]]
<!-- generated:end -->
