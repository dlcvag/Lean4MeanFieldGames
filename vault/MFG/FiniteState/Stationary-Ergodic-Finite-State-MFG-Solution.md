---
type: "definition"
title: "Stationary ergodic finite-state MFG equation system, separated form"
summary: "A value vector, probability vector and constant satisfying a separated stationary finite-state Hamilton–Jacobi equation and the stationary Kolmogorov equation, for unrestricted Hamiltonians, rates and coupling."
tags: ["mfg", "finite-state", "stationary"]
aliases: []
lean: ["MFG.FiniteState.IsStationaryErgodicMFGSolution"]
sources: ["gomesContinuousTimeFinite2013"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $\iota$ be a finite type, let $H : \iota \to (\iota \to \mathbb{R}) \to \mathbb{R}$, let $Q : \iota \to (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $F : (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $u, m : \iota \to \mathbb{R}$, and let $\overline{H} \in \mathbb{R}$. The triple $(u, m, \overline{H})$ satisfies the stationary ergodic finite-state MFG equations if:
- $m$ belongs to the [[Finite-State-Probability-Simplex|finite-state probability simplex]] $\Delta(\iota)$;
- for every $i \in \iota$, $H_i(\Delta_i u) = F_i(m) + \overline{H}$, where $\Delta_i u$ is the [[Finite-State-Difference-Vector|finite-state difference vector]];
- for every $i \in \iota$, $\sum_{j \in \iota} m_j Q_{ji}(\Delta_j u) = 0$.

The Hamiltonian is in separated form: $H_i$ depends on $\Delta_i u$ only, the population enters only through $F_i(m)$, and the rates $Q_j$ do not depend on $m$. The data are unrestricted: $H$, $Q$ and $F$ are arbitrary functions with no relation between $H$ and $Q$, and the matrix $(j, i) \mapsto Q_{ji}(p)$ need not be a [[Markov-Transition-Rate-Matrix|Markov transition rate matrix]]. Only $m$ is required to be a probability vector. The vector $u$ is not normalized: $(u + c\mathbf{1}, m, \overline{H})$ is a solution whenever $(u, m, \overline{H})$ is.

This predicate describes the source's stationary solution, for a separated Hamiltonian, when, in addition, for every $p$ the matrix $(j, i) \mapsto Q_{ji}(p)$ is a Markov transition rate matrix, and $H$ and $Q$ come from one running-cost minimization: $-H_j$ is the minimized Hamiltonian of a player in state $j$ and $Q_j$ its minimizing rate vector. Theorems that need these conditions carry them as hypotheses.

## Why it matters

This is the ergodic cell problem of continuous-time finite-state mean-field games: $\overline{H}$ is the ergodic constant, $u$ the stationary value up to a constant, and $m$ a distribution invariant under the rates $Q$. If $(u, m, \overline{H})$ solves the time-independent system, then $(u + \overline{H} t \mathbf{1}, m)$ solves the time-dependent one. [[Stationary-Ergodic-Finite-State-Unique-Distribution-And-Hbar]] proves that $m$ and $\overline{H}$ are unique under zero row sums of $Q$, the inequality $H_j(p_2) - H_j(p_1) + \sum_i Q_{ji}(p_1)(p_{2,i} - p_{1,i}) \ge 0$, and strict Lasry–Lions monotonicity of $F$ on $\Delta(\iota)$.

## Behaviour

No Lean example tests this definition; the following are checked by hand.

- Non-vacuity: for nonempty $\iota$, $H = 0$, $Q = 0$, $F = 0$, $u = 0$, $\overline{H} = 0$ and any $m \in \Delta(\iota)$ satisfy the predicate. For empty $\iota$, $m \in \Delta(\iota)$ fails, so there is no solution.
- Rates that are not Markov are accepted: take two states, the constant matrix $Q = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$, $H_j(p) = -\sum_i Q_{ji} p_i$, $F(m) = m$, $u = 0$, $m = (1/2, 1/2)$ and $\overline{H} = -1/2$. Then $H_j(0) = 0 = 1/2 - 1/2$ and $m Q = 0$, so the predicate holds. The off-diagonal entries of $Q$ are negative, so this is not a game with admissible transition rates. The data also satisfy every hypothesis of the uniqueness theorem above, which asks for zero row sums but not for nonnegative off-diagonal rates.

## Fidelity

The source is Gomes, Mohr, and Souza (2013), Section 2.12, Definition 3, equation (29), p. 117: a triple $(\bar\theta, \bar u, \kappa) \in S^d \times \mathbb{R}^d \times \mathbb{R}$ is a stationary solution if $\sum_j \bar\theta^j \alpha^*_i(\Delta_j \bar u, \bar\theta, j) = 0$ and $h(\Delta_i \bar u, \bar\theta, i) = \kappa$ for every $i$. There $h$ is the minimized Hamiltonian and $\alpha^*$ the minimizing rates of a running cost (Section 2.4, equations (4)–(6), pp. 104–105), so the rates are those of a Markov generator and $\alpha^*$ is a supergradient of $h$ (Proposition 1, equation (7), p. 105).

**Restricted case.** In the source, $h$ and $\alpha^*$ depend jointly on the difference vector and the distribution $\theta$. The Lean predicate covers only the separated form $h(\Delta_i z, \theta, i) = \tilde h(\Delta_i z, i) + f^i(\theta)$, which the source introduces in Section 2.8, p. 110, as a sufficient condition for its monotonicity assumptions; in that case the rates $\alpha^*$ do not depend on $\theta$. The identifications are $H_i = -\tilde h(\cdot, i)$, $F = f$, $Q_{ji}(p) = \alpha^*_i(p, j)$ and $\overline{H} = -\kappa$: then $h(\Delta_i u, m, i) = \kappa$ reads $H_i(\Delta_i u) = F_i(m) + \overline{H}$. Stationary solutions with a non-separated $h$, or with rates that depend on $m$, are not covered.

Within the separated case, the definition drops the Markov property of $Q$ and the relation between $H$ and $Q$, as the Statement says. The source also leaves $\bar u$ unnormalized; its uniqueness statement (Section 2.13, Theorem 3(b), p. 118) is up to addition of a constant to $\bar u$.

Gomes, Pimentel, and Voskanyan (2016), Section 1.1.4, equation (1.21), printed p. 12, is a continuous-space analogue on the torus, not a source for this note.

Vacuity check: satisfied by the zero-data example in Behaviour, which has Markov rates. No derivative, integral or division appears. The definition is in `lean/MFG/Spec/FiniteState/Basic.lean`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.FiniteState.IsStationaryErgodicMFGSolution`, in `MFG.Spec.FiniteState.Basic`

```lean
MFG.FiniteState.IsStationaryErgodicMFGSolution.{u_1} {ι : Type u_1} [Fintype ι]
  (H : ι → (ι → ℝ) → ℝ) (Q : ι → (ι → ℝ) → ι → ℝ) (F : (ι → ℝ) → ι → ℝ) (u m : ι → ℝ) (Hbar : ℝ) :
  Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
