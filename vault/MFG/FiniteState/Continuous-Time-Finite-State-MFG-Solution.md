---
type: "definition"
title: "Continuous-time finite-state MFG equation system"
summary: "A value and population trajectory satisfying the finite-state Hamilton–Jacobi and Kolmogorov ODEs on [0, T] with initial-terminal data, for unrestricted Hamiltonians, rates, initial vector and horizon."
tags: ["mfg", "finite-state"]
aliases: []
lean: ["MFG.FiniteState.IsFiniteStateMFGSolution"]
sources: ["gomesContinuousTimeFinite2013"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $\iota$ be a finite type, let $H : \mathbb{R} \to \iota \to (\iota \to \mathbb{R}) \to (\iota \to \mathbb{R}) \to \mathbb{R}$, let $Q : \mathbb{R} \to \iota \to (\iota \to \mathbb{R}) \to (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $m_0 : \iota \to \mathbb{R}$, let $u_T : (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $T \in \mathbb{R}$, and let $u, m : \mathbb{R} \to \iota \to \mathbb{R}$. The pair $(u, m)$ satisfies the continuous-time finite-state MFG equations on $[0, T]$ if:
- $m(0) = m_0$ and $u(T) = u_T(m(T))$;
- for every $t \in [0, T]$ and every $i \in \iota$, the function $s \mapsto u_i(s)$ is differentiable within $[0, T]$ at $t$ with derivative $H_i(t, \Delta_i u(t), m(t))$, where $\Delta_i u(t)$ is the [[Finite-State-Difference-Vector|finite-state difference vector]];
- for every $t \in [0, T]$ and every $i \in \iota$, the function $s \mapsto m_i(s)$ is differentiable within $[0, T]$ at $t$ with derivative $\sum_{j \in \iota} m_j(t) Q_{ji}(t, \Delta_j u(t), m(t))$.

The data are unrestricted. $H$ and $Q$ are arbitrary real functions with no relation between them; the matrix $(j, i) \mapsto Q_{ji}(t, p, m)$ need not be a [[Markov-Transition-Rate-Matrix|Markov transition rate matrix]]; $m_0$ and $m(t)$ need not lie in the [[Finite-State-Probability-Simplex|finite-state probability simplex]] $\Delta(\iota)$; and $T$ is any real number. For $T < 0$ the interval $[0, T]$ is empty, so only the two endpoint conditions remain; for $T = 0$ the derivative conditions within $\{0\}$ hold for every value of the derivative.

This predicate describes the source's mean-field game solution when, in addition, $T > 0$; $m(t) \in \Delta(\iota)$ for $t \in [0, T]$, with $m_0 \in \Delta(\iota)$; for all $t$, $p$ and $m$ the matrix $(j, i) \mapsto Q_{ji}(t, p, m)$ is a Markov transition rate matrix; and $H$ and $Q$ come from one running-cost minimization: $H_i = -h(\cdot, m, i)$, where $h$ is the minimized Hamiltonian of the reference player in state $i$, and $Q_{i}(\cdot, m) = \alpha^*(\cdot, m, i)$ is its minimizing rate vector. Theorems that need these conditions carry them as hypotheses.

## Why it matters

This forward–backward ODE system is the finite-state analogue of the time-dependent mean-field game PDE system: the backward Hamilton–Jacobi equation gives the value of the reference player, and the forward Kolmogorov equation transports the population under the rates that player chooses. [[Continuous-Time-Finite-State-MFG-Unique]] proves uniqueness for it under $0 \le T$, probability-valued trajectories, Markov rate matrices, a separated Hamiltonian $H_0 - F$ with $-Q$ a subgradient of $H_0$, and Lasry–Lions monotone couplings.

## Behaviour

No Lean example tests this definition; the following are checked by hand.

- Non-vacuity in the source's setting: for $T > 0$, nonempty $\iota$, $H = 0$, $Q = 0$ (a Markov rate matrix), $u_T = 0$, $u = 0$ and $m(t) = m_0 \in \Delta(\iota)$ constant, every clause holds.
- Signed populations are accepted: on a one-state space take $T = 1$, $H = 0$, $Q = 0$, $u_T = 0$, $u = 0$ and $m(t) = m_0 = -1$. Both derivatives are $0$, the endpoint conditions hold and $Q$ is a Markov rate matrix, so the predicate holds, but $m$ is not a probability vector.
- Rates that are not Markov are accepted, and then mass is not conserved: on one state take $Q = 1$, $H = 0$, $u = 0$, $m_0 = 1$ and $m(t) = e^t$. Every clause holds, and the total mass grows.
- Negative horizons are accepted: for $T < 0$ any $u$, $m$ with $m(0) = m_0$ and $u(T) = u_T(m(T))$ satisfies the predicate.

## Fidelity

The source is Gomes, Mohr, and Souza (2013), Section 2.6, equations (12)–(13), p. 108, which defines a solution of the mean-field game for given $T$, $\theta_0$, $c$, $\psi$ as a solution of
$$
\frac{d}{dt}\theta^i = \sum_j \theta^j \alpha^*_i(\Delta_j u, \theta, j), \qquad -\frac{d}{dt} u^i = h(\Delta_i u, \theta, i), \qquad \theta(0) = \theta_0, \quad u^i(T) = \psi^i(\theta(T)).
$$
There $T > 0$ (Section 2.3, p. 104), $\theta(t)$ and $\theta_0$ lie in the probability simplex $S^d$ (Sections 2 and 2.1, pp. 102–103), $h$ is the generalized Legendre transform of the running cost and $\alpha^*$ its minimizer (Section 2.4, equations (4)–(6), pp. 104–105), so the rates $\alpha^*_j(\cdot, \theta, i)$, $j \ne i$, are nonnegative and $\alpha^*_i(\cdot, \theta, i) = -\sum_{j \ne i} \alpha^*_j(\cdot, \theta, i)$. The rates and $h$ are tied together: $\alpha^*$ is a supergradient of $h$ (Proposition 1, equation (7), p. 105).

The Lean predicate keeps the equations and drops the conditions on the data. Writing $H = -h$ turns $-\dot u_i = h$ into $\dot u_i = H_i$, and $Q_{ji}(t, p, m) = \alpha^*_i(p, m, j)$ is the source's rate from $j$ to $i$; with these identifications the four clauses are (12)–(13). The probability conditions on $m_0$ and $m(t)$, the Markov property of $Q$, the relation between $H$ and $Q$ and the condition $T > 0$ are not part of the definition, as the Statement says. The time dependence of $H$ and $Q$ is a generalization: the source's $h$ and $\alpha^*$ do not depend on $t$. The terminal condition $u(T) = u_T(m(T))$ is the source's $\psi(\theta(T))$.

Gomes, Pimentel, and Voskanyan (2016), Section 1.1.3, equation (1.18), printed p. 12, is the continuous-space counterpart of this system; it treats PDEs on the torus, not finite-state ODEs, and is not a source for this note.

Vacuity check: both ODEs use `HasDerivWithinAt` on `Icc 0 T`, so there is no `deriv = 0` fallback where a trajectory is not differentiable. The clauses are vacuous for $T < 0$ and degenerate at $T = 0$, as stated in the Statement. No integral or division appears. The definition is in `lean/MFG/Spec/FiniteState/Basic.lean`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.FiniteState.IsFiniteStateMFGSolution`, in `MFG.Spec.FiniteState.Basic`

```lean
MFG.FiniteState.IsFiniteStateMFGSolution.{u_1} {ι : Type u_1} [Fintype ι]
  (H : ℝ → ι → (ι → ℝ) → (ι → ℝ) → ℝ) (Q : ℝ → ι → (ι → ℝ) → (ι → ℝ) → ι → ℝ) (m₀ : ι → ℝ)
  (uT : (ι → ℝ) → ι → ℝ) (T : ℝ) (u m : ℝ → ι → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
