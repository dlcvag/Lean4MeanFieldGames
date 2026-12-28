---
type: "theorem"
title: "Vanishing time derivative of the total Hamiltonian in potential finite-state MFGs"
summary: "Along solutions of an autonomous potential finite-state MFG ODE system, the total Hamiltonian has zero time derivative."
tags: ["mfg", "finite-state", "potential", "conservation", "project-lemma"]
aliases: []
lean: ["MFG.Potential.hasDerivWithinAt_totalHamiltonian_zero"]
challenge: "Challenges.MFG.Potential.FiniteState"
sources: ["GPV", "gomesContinuousTimeFinite2013"]
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type, let $H_0 : \iota \to (\iota \to \mathbb{R}) \to \mathbb{R}$, let $Q : \iota \to (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $\Phi : (\iota \to \mathbb{R}) \to \mathbb{R}$, let $F : (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $m_0 : \iota \to \mathbb{R}$, let $u_T : (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $T \in \mathbb{R}$, let $u, m : \mathbb{R} \to \iota \to \mathbb{R}$, and let $t \in [0, T]$. Suppose that:
- $(u, m)$ is a [[Continuous-Time-Finite-State-MFG-Solution|continuous-time finite-state MFG solution]] on $[0, T]$ for the autonomous separated Hamiltonian $(\_, i, p, \mu) \mapsto H_0(i, p) - F_i(\mu)$, rate family $(\_, i, p, \_) \mapsto Q_i(p)$, initial data $m_0$, and terminal cost $u_T$;
- $\sum_{i \in \iota} Q_{ji}(p) = 0$ for every $j \in \iota$ and every $p : \iota \to \mathbb{R}$;
- for every $i \in \iota$, $H_0(i, \cdot)$ is Fréchet differentiable within $\{q : \iota \to \mathbb{R} \mid q_i = 0\}$ at $\Delta_i u(t)$ with derivative $v \mapsto -\sum_{j \in \iota} Q_{ij}(\Delta_i u(t)) v_j$, where $\Delta_i u(t)$ is the [[Finite-State-Difference-Vector|finite-state difference vector]];
- $\Phi$ is Fréchet differentiable within $\{\mu : \iota \to \mathbb{R} \mid \sum_{i \in \iota} \mu_i = \sum_{i \in \iota} m_{0,i}\}$ at $m(t)$ with derivative $v \mapsto \sum_{i \in \iota} F_i(m(t)) v_i$.

Then the total Hamiltonian
$$
s \mapsto \left(\sum_{i \in \iota} m_i(s) H_0(i, \Delta_i u(s))\right) - \Phi(m(s))
$$
is differentiable within $[0, T]$ at $t$ with derivative $0$.

## Why it matters

This expresses the Hamiltonian conservation law for autonomous potential finite-state mean-field games at the level of time derivatives and immediately yields global energy conservation in [[Potential-Finite-State-Total-Hamiltonian-Conservation]].

## Proof idea

By [[Kolmogorov-Mass-Conservation]], $m(s)$ stays in the constant-mass hyperplane $\{\mu \mid \sum_i \mu_i = \sum_i m_{0,i}\}$ for all $s \in [0, T]$, and $(\Delta_i u(s))_i = 0$ holds identically. Applying the Fréchet chain rule along both ODEs in $(u, m)$ gives the derivatives of $s \mapsto H_0(i, \Delta_i u(s))$ and $s \mapsto \Phi(m(s))$. Expanding the product rule on $\sum_i m_i(s) H_0(i, \Delta_i u(s))$ and applying the zero-row-sum weak generator identity to the term involving $\dot{u}$ cancels every summand identically.

## Fidelity

The arXiv preprint arXiv:1203.3173v1 of Gomes, Mohr and Souza (2013) was used for this note, so the section, result and page numbers below are those of the preprint and may differ from the published version. The preprint has no Section 7 and no Proposition 7 on this. Its potential games are in Section 5. Section 5.1 (printed p. 27) writes $H(u,\theta)=\sum_i\theta_i\tilde h(\Delta_iu,i)+F(\theta)$, equation (55), shows that (12) is the Hamiltonian flow (56), and says in one sentence, without proof, that the Hamiltonian is preserved by the flow. The Lean statement is the pointwise derivative form in a general setting (a potential $\Phi$ with Fréchet derivatives within the constant-mass hyperplane, and rate-driven $H_0$). It is a project lemma, with the preprint's Section 5.1 sentence as context. Gomes, Pimentel and Voskanyan (2016), Section 6.7, Proposition 6.14, printed p. 67, is the continuous-state analogue (context only). As recorded in Finding F2 of `docs/proposals/FINITE-STATE-MFG.md`, restricting the Fréchet derivatives to $\{q \mid q_i = 0\}$ and $\{\mu \mid \sum_i \mu_i = \sum_i m_{0,i}\}$ via `HasFDerivWithinAt` accommodates both off-diagonal finite-state Hamiltonians and simplex potentials such as Gibbs entropy $\Phi(m) = \sum_i m_i \log m_i$ with $F_i(m) = \log m_i$, while genuinely deriving time derivatives from both ODEs.

Vacuity check: uses genuine `HasFDerivWithinAt` and `HasDerivWithinAt` (avoiding `fderiv = 0` and `deriv = 0` vacuity); `t ∈ Icc 0 T` implies $0 \le T$. At $T = 0$, `Icc 0 0 = {0}` makes `HasDerivWithinAt` degenerate, while for $T > 0$ it is a genuine derivative on $[0, T]$. Satisfiable on any finite type $\iota$ (e.g., $H_0 = 0$, $Q = 0$, $\Phi = 0$, $F = 0$). Omitted from challenges because `MFG.FiniteState.IsFiniteStateMFGSolution` and `MFG.FiniteState.stateDiff` currently reside in `lean/MFG/FiniteState/Basic.lean` outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Potential.FiniteState`

**Lean:** `MFG.Potential.hasDerivWithinAt_totalHamiltonian_zero`, in `MFG.Potential.FiniteState`

```lean
MFG.Potential.hasDerivWithinAt_totalHamiltonian_zero.{u_1} {ι : Type u_1} [Fintype ι]
  {H₀ : ι → (ι → ℝ) → ℝ} {Q : ι → (ι → ℝ) → ι → ℝ} {Φ : (ι → ℝ) → ℝ} {F : (ι → ℝ) → ι → ℝ}
  {m₀ : ι → ℝ} {uT : (ι → ℝ) → ι → ℝ} {T : ℝ} {u m : ℝ → ι → ℝ}
  (hSol :
    MFG.FiniteState.IsFiniteStateMFGSolution (fun x i p μ => H₀ i p - F μ i)
      (fun x i p x_1 => Q i p) m₀ uT T u m)
  (hRow : ∀ (j : ι) (p : ι → ℝ), ∑ i, Q j p i = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
  (hGradH :
    ∀ (i : ι),
      HasFDerivWithinAt (H₀ i)
        (-∑ j, Q i (MFG.FiniteState.stateDiff (u t) i) j • ContinuousLinearMap.proj j) {q | q i = 0}
        (MFG.FiniteState.stateDiff (u t) i))
  (hGradΦ :
    HasFDerivWithinAt Φ (∑ i, F (m t) i • ContinuousLinearMap.proj i) {μ | ∑ i, μ i = ∑ i, m₀ i}
      (m t)) :
  HasDerivWithinAt (fun s => ∑ i, m s i * H₀ i (MFG.FiniteState.stateDiff (u s) i) - Φ (m s)) 0
    (Set.Icc 0 T) t
```

**Proof record:** [[Potential-Finite-State-Total-Hamiltonian-Deriv-Zero.proof]]

## Lean dependencies

- [[Continuous-Time-Finite-State-MFG-Solution]]
- [[Finite-State-Difference-Vector]]
<!-- generated:end -->
