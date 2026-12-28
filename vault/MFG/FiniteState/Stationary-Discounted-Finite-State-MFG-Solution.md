---
type: "definition"
title: "Stationary discounted finite-state MFG equation system"
summary: "A value vector and probability vector satisfying a stationary discounted finite-state Hamilton–Jacobi equation and an inflow balance equation, for an unrestricted discount, Hamiltonians, rates and reference vector."
tags: ["mfg", "finite-state", "stationary", "project-lemma"]
aliases: []
lean: ["MFG.FiniteState.IsStationaryDiscountedMFGSolution"]
sources: ["gomesContinuousTimeFinite2013", "ferreiraSolvingMeanFieldGames2025"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $\iota$ be a finite type, let $\beta \in \mathbb{R}$, let $H : \iota \to (\iota \to \mathbb{R}) \to \mathbb{R}$, let $Q : \iota \to (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $F : (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, and let $m_0, u, m : \iota \to \mathbb{R}$. The pair $(u, m)$ satisfies the stationary discounted finite-state MFG equations if:
- $m$ belongs to the [[Finite-State-Probability-Simplex|finite-state probability simplex]] $\Delta(\iota)$;
- for every $i \in \iota$, $\beta u_i + H_i(\Delta_i u) = F_i(m)$, where $\Delta_i u$ is the [[Finite-State-Difference-Vector|finite-state difference vector]];
- for every $i \in \iota$, $\beta (m_i - m_{0,i}) = \sum_{j \in \iota} m_j Q_{ji}(\Delta_j u)$.

The data are unrestricted: $\beta$ is any real number, including $\beta \le 0$; $H$, $Q$ and $F$ are arbitrary functions with no relation between $H$ and $Q$; the matrix $(j, i) \mapsto Q_{ji}(p)$ need not be a [[Markov-Transition-Rate-Matrix|Markov transition rate matrix]]; and $m_0$ is any real vector. Only $m$ is required to be a probability vector.

The system models a discounted stationary game with inflow distribution $m_0$ when, in addition, $\beta > 0$, $m_0 \in \Delta(\iota)$, for every $p$ the matrix $(j, i) \mapsto Q_{ji}(p)$ is a Markov transition rate matrix, and $H$ and $Q$ come from one optimization, for instance in the sense that $-Q_j(p)$ is a subgradient of a convex $H_j$ at $p$. Theorems that need these conditions carry them as hypotheses.

## Why it matters

It is the finite-state counterpart of discounted stationary mean-field games: the discount $\beta$ replaces the ergodic constant, and the inflow vector $m_0$ balances the population. [[Stationary-Discounted-Finite-State-Unique]] proves that two solutions with the same data have the same $m$ and the same $u$, not just $u$ up to a constant, under $\beta > 0$, Markov rate matrices, the inequality $H_j(p_2) - H_j(p_1) + \sum_i Q_{ji}(p_1)(p_{2,i} - p_{1,i}) \ge 0$ for all $j$, $p_1$, $p_2$, and strict Lasry–Lions monotonicity of $F$ on $\Delta(\iota)$. A positive discount alone does not give uniqueness; see Behaviour.

## Behaviour

No Lean example tests this definition; the following are checked by hand.

- Non-vacuity: for nonempty $\iota$, any $\beta$, $H = 0$, $Q = 0$, $F = 0$, $u = 0$ and $m = m_0 \in \Delta(\iota)$ satisfy the predicate. For empty $\iota$, $m \in \Delta(\iota)$ fails, so there is no solution.
- Data outside the discounted model are accepted: with one state, $\beta = 0$, $H = Q = F = 0$, $m = 1$, $m_0 = -5$ and $u = 7$, every condition holds. With $\beta = -1$, $H = Q = F = 0$, $u = 0$ and $m = m_0 = 1$, every condition holds.
- Positive discount does not give uniqueness without the hypotheses linking $H$ and $Q$: take two states, $\beta = 1$, $m_0 = m = (1/2, 1/2)$, $F = 0$, $Q = 0$ (a Markov rate matrix), $H_1(p) = p_2/2$ and $H_2(p) = p_1/2$. For every real $a$, $u = (a, -a)$ is a solution: $\Delta_1 u = (0, -2a)$ and $\Delta_2 u = (2a, 0)$, so both value equations read $0 = 0$, and both balance equations read $0 = 0$. The full value vector is not unique. Here $-Q_j$ is not a subgradient of $H_j$, and $F$ is not strictly monotone.
- With Markov rates the balance equations, summed over $i$, give $\beta(1 - \sum_i m_{0,i}) = 0$, so for $\beta \ne 0$ they force $\sum_i m_{0,i} = 1$, but not $m_0 \ge 0$.

## Fidelity

**Project definition, with no printed finite-state source.** No source in `literature/` prints this system. It is the project's discounted variant of the stationary finite-state system of Gomes, Mohr, and Souza (2013), Section 2.12, Definition 3, equation (29), p. 117, which is ergodic: a triple $(\bar\theta, \bar u, \kappa)$ with $\bar\theta$ a probability vector, $\sum_j \bar\theta^j \alpha^*_i(\Delta_j \bar u, \bar\theta, j) = 0$ and $h(\Delta_i \bar u, \bar\theta, i) = \kappa$. That paper has no discounted system. The discount and inflow structure is modelled on the continuum torus system of Ferreira, Gomes, and Üçer (2026), Section 1, Problem 1.1, equation (1.1), p. 2 of the revised manuscript in `literature/`: $-u - H(x, Du, m) + V = 0$ and $m - \operatorname{div}(m D_pH(x, Du, m)) - 1 = 0$, with $m \ge 0$. That is a continuum equation with unit discount and uniform inflow, and a different object. The note carries the tag `project-lemma`, because with no printed source the panel's agreement is its only evidence.

Read against those models, $\beta u_i + H_i(\Delta_i u) = F_i(m)$ uses the sign convention $H = -h$ of the continuous-time note, with $F$ the population coupling, and the balance equation is stationarity of $\dot m = Q^{\top} m - \beta(m - m_0)$ for the rate matrix $Q$ at the optimal controls. As the Statement says, the predicate does not require $\beta > 0$, $m_0 \in \Delta(\iota)$, Markov rates or any relation between $H$ and $Q$.

Vacuity check: satisfied for every $\beta$ by the zero-data example in Behaviour, which has $m_0 \in \Delta(\iota)$ and Markov rates. No derivative, integral or division appears. The definition is in `lean/MFG/Spec/FiniteState/Basic.lean`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.FiniteState.IsStationaryDiscountedMFGSolution`, in `MFG.Spec.FiniteState.Basic`

```lean
MFG.FiniteState.IsStationaryDiscountedMFGSolution.{u_1} {ι : Type u_1} [Fintype ι] (β : ℝ)
  (H : ι → (ι → ℝ) → ℝ) (Q : ι → (ι → ℝ) → ι → ℝ) (F : (ι → ℝ) → ι → ℝ) (m₀ u m : ι → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
