---
type: "theorem"
title: "Discrete-time Bellman verification lower bound"
summary: "A subsolution of the discrete-time Bellman equation bounds the expected running plus terminal cost from below along any Markov kernel sequence."
tags: ["mfg", "finite-state", "control", "discrete-time", "project-lemma"]
aliases: []
lean: ["MFG.FiniteState.discrete_time_verification_le_cost"]
challenge: "Challenges.MFG.FiniteState.Verification"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type, let $N \in \mathbb{N}$, let $c : \mathbb{N} \to \iota \to (\iota \to \mathbb{R}) \to \mathbb{R}$, let $u, m : \mathbb{N} \to \iota \to \mathbb{R}$, and let $\alpha : \mathbb{N} \to \iota \to \iota \to \mathbb{R}$. Suppose that:
- for every $k < N$, $\alpha(k)$ is a [[Discrete-Time-Markov-Kernel|discrete-time Markov kernel]];
- $m_i(0) \ge 0$ for every $i \in \iota$;
- for every $k < N$ and every $j \in \iota$, $m_j(k + 1) = \sum_{i \in \iota} m_i(k) \alpha_{ij}(k)$;
- for every $k < N$ and every $i \in \iota$, $u_i(k) \le c(k, i, \alpha_i(k)) + \sum_{j \in \iota} \alpha_{ij}(k) u_j(k + 1)$.

Then
$$
\sum_{i \in \iota} m_i(0) u_i(0)
  \le \left(\sum_{k = 0}^{N - 1} \sum_{i \in \iota} m_i(k) c(k, i, \alpha_i(k))\right)
    + \sum_{i \in \iota} m_i(N) u_i(N).
$$

## Why it matters

This is the lower-bound half of the discrete-time dynamic programming verification theorem: no admissible Markov control sequence $\alpha$ can achieve a lower expected cost than $\sum_i m_i(0) u_i(0)$.

## Proof idea

First show by induction on $k \le N$ that $m_i(k) \ge 0$ for all $i \in \iota$, using $m_i(0) \ge 0$ and nonnegativity of the Markov kernel entries $\alpha_{ij}(k)$. Then prove by induction on $K \le N$ that $\sum_i m_i(0) u_i(0) \le \sum_{k = 0}^{K - 1} \sum_i m_i(k) c(k, i, \alpha_i(k)) + \sum_i m_i(K) u_i(K)$, multiplying the Bellman inequality at step $K$ by $m_i(K) \ge 0$, summing over $i$, and exchanging finite sums via the forward step equation.

## Fidelity

The setting is that of Gomes, Mohr and Souza (2010) (context only; that paper is not in the project's literature, so nothing in it has been checked). Reading: the statement concerns one given Markov kernel sequence (a fixed policy), and says that a function satisfying the one-step Bellman inequality along it bounds the accumulated cost from below; it is not a statement about optimization over all policies. It is stated for arbitrary nonnegative initial weights $m(0)$ (not necessarily summing to $1$) and time-dependent costs $c$. No source prints this result; it is a project lemma.

Vacuity check: pure finite-sum statement with no derivatives, integrals, or divisions; satisfiable for any $N \in \mathbb{N}$ on nonempty $\iota$. Nonnegativity of $m(k)$ is proved from $m(0) \ge 0$ and `IsMarkovKernel` rather than assumed for all $k$. Omitted from challenges because `MFG.FiniteState.IsMarkovKernel` currently resides in `lean/MFG/FiniteState/Basic.lean` outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.FiniteState.Verification`

**Lean:** `MFG.FiniteState.discrete_time_verification_le_cost`, in `MFG.FiniteState.Verification`

```lean
MFG.FiniteState.discrete_time_verification_le_cost.{u_1} {ι : Type u_1} [Fintype ι] {N : ℕ}
  {c : ℕ → ι → (ι → ℝ) → ℝ} {u m : ℕ → ι → ℝ} {α : ℕ → ι → ι → ℝ}
  (hα : ∀ k < N, MFG.FiniteState.IsMarkovKernel (α k)) (hm₀_nonneg : ∀ (i : ι), 0 ≤ m 0 i)
  (hm_step : ∀ k < N, ∀ (j : ι), m (k + 1) j = ∑ i, m k i * α k i j)
  (hu_le : ∀ k < N, ∀ (i : ι), u k i ≤ c k i (α k i) + ∑ j, α k i j * u (k + 1) j) :
  ∑ i, m 0 i * u 0 i ≤ ∑ k ∈ Finset.range N, ∑ i, m k i * c k i (α k i) + ∑ i, m N i * u N i
```

**Proof record:** [[Discrete-Time-Verification-Lower-Bound.proof]]

## Lean dependencies

- [[Discrete-Time-Markov-Kernel]]
<!-- generated:end -->
