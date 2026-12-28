---
type: "definition"
title: "Discrete-time finite-state MFG equation system with own-row costs"
summary: "A horizon-N sequence of value vectors, population vectors and Markov kernels satisfying the discrete-time Bellman and forward equations with own-row costs, for an unrestricted initial vector."
tags: ["mfg", "finite-state", "discrete-time"]
aliases: []
lean: ["MFG.FiniteState.IsDiscreteTimeMFGSolution"]
sources: ["gomesDiscreteTimeFinite2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $\iota$ be a finite type, let $N \in \mathbb{N}$, let $c : \mathbb{N} \to \iota \to (\iota \to \mathbb{R}) \to (\iota \to \mathbb{R}) \to \mathbb{R}$, let $m_0 : \iota \to \mathbb{R}$, let $u_N : (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $u, m : \mathbb{N} \to \iota \to \mathbb{R}$, and let $P : \mathbb{N} \to \iota \to \iota \to \mathbb{R}$. The triple $(u, m, P)$ satisfies the discrete-time finite-state MFG equations on horizon $N$ if:
- $m(0) = m_0$ and $u(N) = u_N(m(N))$;
- for every $k < N$, $P(k)$ is a [[Discrete-Time-Markov-Kernel|discrete-time Markov kernel]];
- for every $k < N$ and every $i \in \iota$,
$$
u_i(k) = c(k, i, P_i(k), m(k)) + \sum_{j \in \iota} P_{ij}(k) u_j(k + 1)
$$
and for every $p$ in the [[Finite-State-Probability-Simplex|finite-state probability simplex]] $\Delta(\iota)$,
$$
u_i(k) \le c(k, i, p, m(k)) + \sum_{j \in \iota} p_j u_j(k + 1);
$$
- for every $k < N$ and every $j \in \iota$, $m_j(k + 1) = \sum_{i \in \iota} m_i(k) P_{ij}(k)$.

Here $c(k, i, p, m)$ is the expected one-step cost of a player in state $i$ at step $k$ who uses the transition row $p$ when the population vector is $m$; it depends on the player's own row only. The other data are unrestricted: $m_0$ is any real vector, so $m(k)$ may have negative entries or total mass other than $1$; $c$ and $u_N$ are arbitrary functions; and $N = 0$ is allowed, in which case only the endpoint conditions remain. The rows $P_i(k)$, $k < N$, are probability vectors by the kernel condition.

This predicate describes a solution of the source's mean-field game with own-row costs when, in addition, $m_0 \in \Delta(\iota)$; then $m(k) \in \Delta(\iota)$ for every $k \le N$, by induction on the forward equation. Theorems that need it carry $m_0 \in \Delta(\iota)$ as a hypothesis.

## Why it matters

At each step $k < N$ every player chooses a transition row that is optimal in the backward Bellman equation, and the population vector moves forward under the chosen kernel $P(k)$. [[Discrete-Time-Finite-State-MFG-Unique]] proves uniqueness for this system with a separated cost, assuming $m_0 \in \Delta(\iota)$, strict single-step minimizers and Lasry–Lions monotone couplings.

## Behaviour

No Lean example tests this definition; the following are checked by hand.

- Non-vacuity in the source's setting: for any $N$ and nonempty $\iota$, take $c = 0$, $u_N = 0$, $u = 0$, $m_0 \in \Delta(\iota)$, any constant Markov kernel $P$, and the induced forward trajectory $m$.
- Signed populations are accepted: with two states, $N = 1$, $c = 0$, $u_N = 0$, $u = 0$, $P(k)$ the identity matrix for every $k$, and $m(k) = m_0 = (-1, 2)$ for every $k$, every clause holds. The total mass is $1$ but the first entry is negative, so this is not a population distribution.
- Unnormalized populations are accepted: the same data with $m(k) = m_0 = (0, 0)$ satisfy every clause.

## Fidelity

The source is Gomes, Mohr, and Souza (2010), Section 1, Definitions 1 and 2, p. 309, and equation (1), p. 310. It fixes $d > 1$ states, a horizon $N \ge 1$, an initial probability vector $\pi^0 \in S$, a terminal cost vector $V^N \in \mathbb{R}^d$, and transition costs $c_{ij}(\pi, P)$ that may depend on the whole transition matrix $P$. A solution is a sequence $(\pi^n, V^n)$, $0 \le n \le N$, such that for each $n \le N - 1$, $V^n_i = \sum_j (c_{ij}(\pi^n, P^n) + V^{n+1}_j) P^n_{ij}$ and $\pi^{n+1}_j = \sum_i \pi^n_i P^n_{ij}$ for some Nash minimizer $P^n$ of $e(\pi^n, \cdot, V^{n+1})$: a stochastic matrix such that replacing any one row $i$ by another probability vector, the others fixed, does not lower $e_i$.

**Restricted case.** The source singles out costs $c_{ij}(\pi, P_{i\cdot})$ that depend on $P$ through the $i$-th row only as Assumption 7 (Section 2, p. 312); it is a special assumption, not part of every game. The Lean cost $c(k, i, p, m)$ sees only the player's own row, so this definition covers only that subclass, with $c(k, i, p, \pi) = \sum_j c_{ij}(\pi, p)\, p_j$. For example, with two states and cost $P_{21}$ in state $1$, the source cost depends on the second row, which no function of $(k, i, p, m)$ can express. Within the subclass, the Nash condition on row $i$ is exactly the inequality against every $p \in \Delta(\iota)$, and the Bellman equality says the chosen row attains it.

Within that subclass the definition differs from the source as follows. It does not require $m_0 \in \Delta(\iota)$, as the Statement says, so it is an equation system to which that condition must be added. It allows the cost to depend on the step $k$, and the terminal cost to depend on the terminal population through $u_N(m(N))$; the source's fixed vector $V^N$ is the case of a constant $u_N$. It allows $N = 0$ and a type $\iota$ with fewer than two elements. Values of $u(k)$, $m(k)$ for $k > N$ and of $P(k)$ for $k \ge N$ are unconstrained.

Vacuity check: satisfied by the zero-cost example in Behaviour, which has $m_0 \in \Delta(\iota)$. No derivative, integral or division appears. The definition is in `lean/MFG/Spec/FiniteState/Basic.lean`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.FiniteState.IsDiscreteTimeMFGSolution`, in `MFG.Spec.FiniteState.Basic`

```lean
MFG.FiniteState.IsDiscreteTimeMFGSolution.{u_1} {ι : Type u_1} [Fintype ι] (N : ℕ)
  (c : ℕ → ι → (ι → ℝ) → (ι → ℝ) → ℝ) (m₀ : ι → ℝ) (uN : (ι → ℝ) → ι → ℝ) (u m : ℕ → ι → ℝ)
  (P : ℕ → ι → ι → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
