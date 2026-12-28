---
type: "theorem"
title: "Discrete-time Bellman verification equality"
summary: "When the discrete-time Bellman equation holds with equality at every step, the initial expected value equals the total expected cost."
tags: ["mfg", "finite-state", "control", "discrete-time", "project-lemma"]
aliases: []
lean: ["MFG.FiniteState.discrete_time_verification_eq_cost"]
challenge: "Challenges.MFG.FiniteState.Verification"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type, let $N \in \mathbb{N}$, let $c : \mathbb{N} \to \iota \to (\iota \to \mathbb{R}) \to \mathbb{R}$, let $u, m : \mathbb{N} \to \iota \to \mathbb{R}$, and let $P : \mathbb{N} \to \iota \to \iota \to \mathbb{R}$. Suppose that for every $k < N$:
- for every $j \in \iota$, $m_j(k + 1) = \sum_{i \in \iota} m_i(k) P_{ij}(k)$;
- for every $i \in \iota$, $u_i(k) = c(k, i, P_i(k)) + \sum_{j \in \iota} P_{ij}(k) u_j(k + 1)$.

Then
$$
\sum_{i \in \iota} m_i(0) u_i(0)
  = \left(\sum_{k = 0}^{N - 1} \sum_{i \in \iota} m_i(k) c(k, i, P_i(k))\right)
    + \sum_{i \in \iota} m_i(N) u_i(N).
$$

## Why it matters

Combined with [[Discrete-Time-Verification-Lower-Bound]], this completes the discrete-time verification theorem: an optimal feedback policy $P$ attaining equality in the Bellman equation achieves the exact minimum expected cost $\sum_i m_i(0) u_i(0)$.

## Proof idea

Prove by induction on $K \le N$ that $\sum_i m_i(0) u_i(0) = \sum_{k = 0}^{K - 1} \sum_i m_i(k) c(k, i, P_i(k)) + \sum_i m_i(K) u_i(K)$: at step $K$, substitute the Bellman equality for $u_i(K)$, expand, and exchange the order of summation to identify $\sum_i m_i(K) P_{ij}(K) = m_j(K + 1)$.

## Fidelity

The setting is that of Gomes, Mohr and Souza (2010) (context only; that paper is not in the project's literature, so nothing in it has been checked). Reading: the statement concerns one given Markov kernel sequence (a fixed policy), a telescoping identity along it; it is not a statement about optimization over all policies. Because no inequality is multiplied by $m_i(k)$, neither `IsMarkovKernel (P k)` nor nonnegativity of $m(0)$ is needed. No source prints this result; it is a project lemma.

Vacuity check: pure finite-sum telescoping identity with no derivatives, integrals, or divisions; satisfiable for any $N \in \mathbb{N}$ and any finite type $\iota$. Its signature uses only Mathlib, so it is included in `Challenges.MFG.FiniteState.Verification`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.FiniteState.Verification`

**Lean:** `MFG.FiniteState.discrete_time_verification_eq_cost`, in `MFG.FiniteState.Verification`

```lean
MFG.FiniteState.discrete_time_verification_eq_cost.{u_1} {ι : Type u_1} [Fintype ι] {N : ℕ}
  {c : ℕ → ι → (ι → ℝ) → ℝ} {u m : ℕ → ι → ℝ} {P : ℕ → ι → ι → ℝ}
  (hm_step : ∀ k < N, ∀ (j : ι), m (k + 1) j = ∑ i, m k i * P k i j)
  (hu_eq : ∀ k < N, ∀ (i : ι), u k i = c k i (P k i) + ∑ j, P k i j * u (k + 1) j) :
  ∑ i, m 0 i * u 0 i = ∑ k ∈ Finset.range N, ∑ i, m k i * c k i (P k i) + ∑ i, m N i * u N i
```

**Proof record:** [[Discrete-Time-Verification-Equality.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
