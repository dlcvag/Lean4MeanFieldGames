---
type: "theorem"
title: "Conservation of the total Hamiltonian in potential finite-state MFGs"
summary: "Along solutions of an autonomous potential finite-state MFG ODE system, the total Hamiltonian is constant on the time interval."
tags: ["mfg", "finite-state", "potential", "conservation", "project-lemma"]
aliases: []
lean: ["MFG.Potential.totalHamiltonian_eq_initial"]
challenge: "Challenges.MFG.Potential.FiniteState"
sources: ["GPV", "gomesContinuousTimeFinite2013"]
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type, let $H_0 : \iota \to (\iota \to \mathbb{R}) \to \mathbb{R}$, let $Q : \iota \to (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $\Phi : (\iota \to \mathbb{R}) \to \mathbb{R}$, let $F : (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $m_0 : \iota \to \mathbb{R}$, let $u_T : (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $T \in \mathbb{R}$ with $0 \le T$, and let $u, m : \mathbb{R} \to \iota \to \mathbb{R}$. Suppose that:
- $(u, m)$ is a [[Continuous-Time-Finite-State-MFG-Solution|continuous-time finite-state MFG solution]] on $[0, T]$ for the autonomous separated Hamiltonian $(\_, i, p, \mu) \mapsto H_0(i, p) - F_i(\mu)$, rate family $(\_, i, p, \_) \mapsto Q_i(p)$, initial data $m_0$, and terminal cost $u_T$;
- $\sum_{i \in \iota} Q_{ji}(p) = 0$ for every $j \in \iota$ and every $p : \iota \to \mathbb{R}$;
- for every $s \in [0, T]$ and every $i \in \iota$, $H_0(i, \cdot)$ is Fréchet differentiable within $\{q : \iota \to \mathbb{R} \mid q_i = 0\}$ at $\Delta_i u(s)$ with derivative $v \mapsto -\sum_{j \in \iota} Q_{ij}(\Delta_i u(s)) v_j$, where $\Delta_i u(s)$ is the [[Finite-State-Difference-Vector|finite-state difference vector]];
- for every $s \in [0, T]$, $\Phi$ is Fréchet differentiable within $\{\mu : \iota \to \mathbb{R} \mid \sum_{i \in \iota} \mu_i = \sum_{i \in \iota} m_{0,i}\}$ at $m(s)$ with derivative $v \mapsto \sum_{i \in \iota} F_i(m(s)) v_i$.

Then for every $t \in [0, T]$,
$$
\left(\sum_{i \in \iota} m_i(t) H_0(i, \Delta_i u(t))\right) - \Phi(m(t))
  = \left(\sum_{i \in \iota} m_{0,i} H_0(i, \Delta_i u(0))\right) - \Phi(m_0).
$$

## Why it matters

Autonomous potential mean-field games are infinite- or finite-dimensional Hamiltonian systems; conservation of the total Hamiltonian is a core structural invariant used for energy estimates and long-time analysis.

## Proof idea

By [[Potential-Finite-State-Total-Hamiltonian-Deriv-Zero]], the energy $E(s) = \sum_i m_i(s) H_0(i, \Delta_i u(s)) - \Phi(m(s))$ has derivative $0$ within $[0, T]$ at every $s \in [0, T]$. Hence $E$ is continuous on $[0, T]$ and both nondecreasing and nonincreasing on $[0, T]$, so $E(t) = E(0)$ for all $t \in [0, T]$, and substituting $m(0) = m_0$ gives the conclusion.

## Fidelity

The arXiv preprint arXiv:1203.3173v1 of Gomes, Mohr and Souza (2013) was used for this note, so the section, result and page numbers below are those of the preprint and may differ from the published version. The preprint has no Section 7 and no Proposition 7 on this. Its potential games are in Section 5. Section 5.1 (printed p. 27) writes $H(u,\theta)=\sum_i\theta_i\tilde h(\Delta_iu,i)+F(\theta)$, equation (55), shows that (12) is the Hamiltonian flow (56), and says in one sentence, without proof, that the Hamiltonian is preserved by the flow. The Lean statement is a general form: a potential $\Phi$ with Fréchet derivatives within the constant-mass hyperplane, and rate-driven $H_0$. It is a project lemma, with the preprint's Section 5.1 sentence as context. Gomes, Pimentel and Voskanyan (2016), Section 6.7, Proposition 6.14, printed p. 67, is the continuous-state analogue (context only).

Vacuity check: $0 \le T$ ensures $[0, T]$ is nonempty; genuine `HasFDerivWithinAt` and `HasDerivWithinAt` hypotheses prevent derivative vacuity; no integral or division appears. Satisfiable on any finite type $\iota$. Omitted from challenges because `MFG.FiniteState.IsFiniteStateMFGSolution` and `MFG.FiniteState.stateDiff` currently reside in `lean/MFG/FiniteState/Basic.lean` outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Potential.FiniteState`

**Lean:** `MFG.Potential.totalHamiltonian_eq_initial`, in `MFG.Potential.FiniteState`

```lean
MFG.Potential.totalHamiltonian_eq_initial.{u_1} {ι : Type u_1} [Fintype ι] {H₀ : ι → (ι → ℝ) → ℝ}
  {Q : ι → (ι → ℝ) → ι → ℝ} {Φ : (ι → ℝ) → ℝ} {F : (ι → ℝ) → ι → ℝ} {m₀ : ι → ℝ}
  {uT : (ι → ℝ) → ι → ℝ} {T : ℝ} {u m : ℝ → ι → ℝ} (hT : 0 ≤ T)
  (hSol :
    MFG.FiniteState.IsFiniteStateMFGSolution (fun x i p μ => H₀ i p - F μ i)
      (fun x i p x_1 => Q i p) m₀ uT T u m)
  (hRow : ∀ (j : ι) (p : ι → ℝ), ∑ i, Q j p i = 0)
  (hGradH :
    ∀ s ∈ Set.Icc 0 T,
      ∀ (i : ι),
        HasFDerivWithinAt (H₀ i)
          (-∑ j, Q i (MFG.FiniteState.stateDiff (u s) i) j • ContinuousLinearMap.proj j)
          {q | q i = 0} (MFG.FiniteState.stateDiff (u s) i))
  (hGradΦ :
    ∀ s ∈ Set.Icc 0 T,
      HasFDerivWithinAt Φ (∑ i, F (m s) i • ContinuousLinearMap.proj i) {μ | ∑ i, μ i = ∑ i, m₀ i}
        (m s))
  {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
  ∑ i, m t i * H₀ i (MFG.FiniteState.stateDiff (u t) i) - Φ (m t) =
    ∑ i, m₀ i * H₀ i (MFG.FiniteState.stateDiff (u 0) i) - Φ m₀
```

**Proof record:** [[Potential-Finite-State-Total-Hamiltonian-Conservation.proof]]

## Lean dependencies

- [[Continuous-Time-Finite-State-MFG-Solution]]
- [[Finite-State-Difference-Vector]]
<!-- generated:end -->
