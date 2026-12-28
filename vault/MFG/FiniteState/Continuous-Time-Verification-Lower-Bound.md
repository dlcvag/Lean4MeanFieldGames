---
type: "theorem"
title: "Continuous-time Hamilton–Jacobi verification lower bound"
summary: "A solution of the backward finite-state Hamilton–Jacobi ODE bounds the running plus terminal expected cost from below along any Markov rate trajectory."
tags: ["mfg", "finite-state", "control", "project-lemma"]
aliases: []
lean: ["MFG.FiniteState.verification_le_cost_of_hj_solution"]
challenge: "Challenges.MFG.FiniteState.Verification"
sources: ["GPV", "gomesContinuousTimeFinite2013"]
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type, let $H, L : \mathbb{R} \to \iota \to (\iota \to \mathbb{R}) \to \mathbb{R}$, let $\alpha : \mathbb{R} \to \iota \to \iota \to \mathbb{R}$, let $m_0 : \iota \to \mathbb{R}$, let $T \in \mathbb{R}$ with $0 \le T$, and let $u, m : \mathbb{R} \to \iota \to \mathbb{R}$. Suppose that:
- for every $t \in [0, T]$ and every $i \in \iota$, the function $s \mapsto u_i(s)$ is differentiable within $[0, T]$ at $t$ with derivative $H_i(t, \Delta_i u(t))$, where $\Delta_i u(t)$ is the [[Finite-State-Difference-Vector|finite-state difference vector]];
- $m$ is a [[Finite-State-Kolmogorov-Solution|finite-state Kolmogorov solution]] on $[0, T]$ with rate family $\alpha$ and initial data $m_0$;
- $\alpha(t)$ is a [[Markov-Transition-Rate-Matrix|Markov transition rate matrix]] for every $t \in [0, T]$;
- $m_{0,i} \ge 0$ for every $i \in \iota$;
- for every $t \in [0, T]$ and every $i \in \iota$,
$$
0 \le H_i(t, \Delta_i u(t)) + L_i(t, \alpha_i(t)) + \sum_{j \in \iota} \alpha_{ij}(t) (\Delta_i u(t))_j;
$$
- the running cost $t \mapsto \sum_{i \in \iota} m_i(t) L_i(t, \alpha_i(t))$ is interval integrable on $[0, T]$ with respect to Lebesgue measure.

Then
$$
\sum_{i \in \iota} m_{0,i} u_i(0)
  \le \int_0^T \sum_{i \in \iota} m_i(t) L_i(t, \alpha_i(t)) \, dt
    + \sum_{i \in \iota} m_i(T) u_i(T).
$$

## Why it matters

This is the lower-bound half of the continuous-time finite-state verification theorem: the value function $u$ solving the backward Hamilton–Jacobi ODE gives a lower bound on the expected total cost of every admissible Markov transition-rate control $\alpha$.

## Proof idea

Differentiate $g(t) = -\sum_i m_i(t) u_i(t)$ within $[0, T]$ using the product rule and the [[Markov-Rate-Matrix-Weak-Generator-Identity|weak generator identity]] to get $g'(t) = -\sum_i m_i(t) (H_i(t, \Delta_i u(t)) + \sum_j \alpha_{ij}(t) (\Delta_i u(t))_j)$. By [[Kolmogorov-Positivity-Preservation]], $m_i(t) \ge 0$ on $[0, T]$, so multiplying the Legendre–Fenchel inequality by $m_i(t)$ gives $g'(t) \le \sum_i m_i(t) L_i(t, \alpha_i(t))$ on $[0, T)$. Integrating this differential inequality on $[0, T]$ via Mathlib's fundamental-theorem inequality yields $g(T) - g(0) \le \int_0^T \sum_i m_i(t) L_i(t, \alpha_i(t)) \, dt$.

## Fidelity

The arXiv preprint arXiv:1203.3173v1 of Gomes, Mohr and Souza (2013) was used for this note, so the section, result and page numbers below are those of the preprint and may differ from the published version. The statement is a project lemma: the sources do not print it. What the preprint proves is Theorem 1 (Section 2.5, printed p. 7): for a fixed distribution path $\theta$ and a solution $u$ of the Hamilton–Jacobi terminal value problem (8), $u$ is the value function of the reference player and the feedback $\alpha^*(\Delta_i u,\theta,i)$ is optimal. Its proof applies Dynkin's formula (10) to $u$ along an arbitrary Markovian control and the Legendre-transform inequality (4), giving the one-player lower bound $u^i(t)\le u^i_\theta(t,\alpha)$. The Lean theorem is a different, deterministic statement: a Kolmogorov-averaged version of that computation for one given rate-matrix trajectory $\alpha(t)$ and one distribution $m$, with the Legendre–Fenchel inequality assumed along $\alpha$, and no stochastic process or optimization over controls. It is not the source theorem. Gomes, Pimentel and Voskanyan (2016), Section 1.1.1, Theorem 1.1, printed p. 11, is the continuous-state analogue and is context only. Rather than defining $H$ as the Legendre transform of $L$ over all rate matrices, the theorem assumes the Legendre–Fenchel inequality directly along the given control $\alpha(t)$. Nonnegativity is required only on $m_0$ (propagated to $[0, T]$ by `kolmogorov_nonneg`).

Vacuity check: `IntervalIntegrable` is explicitly assumed so the Lebesgue integral cannot degenerate to $0$ by non-integrability; `HasDerivWithinAt` on `Icc 0 T` avoids `deriv = 0` vacuity; `0 ≤ T` ensures $[0, T]$ is nonempty. Omitted from challenges because `MFG.FiniteState.stateDiff`, `MFG.FiniteState.IsKolmogorovSolution`, and `MFG.FiniteState.IsMarkovRateMatrix` currently reside in `lean/MFG/FiniteState/Basic.lean` outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.FiniteState.Verification`

**Lean:** `MFG.FiniteState.verification_le_cost_of_hj_solution`, in `MFG.FiniteState.Verification`

```lean
MFG.FiniteState.verification_le_cost_of_hj_solution.{u_1} {ι : Type u_1} [Fintype ι]
  {H L : ℝ → ι → (ι → ℝ) → ℝ} {α : ℝ → ι → ι → ℝ} {m₀ : ι → ℝ} {T : ℝ} {u m : ℝ → ι → ℝ}
  (hT : 0 ≤ T)
  (hu :
    ∀ t ∈ Set.Icc 0 T,
      ∀ (i : ι),
        HasDerivWithinAt (fun s => u s i) (H t i (MFG.FiniteState.stateDiff (u t) i)) (Set.Icc 0 T)
          t)
  (hm : MFG.FiniteState.IsKolmogorovSolution α m₀ T m)
  (hα : ∀ t ∈ Set.Icc 0 T, MFG.FiniteState.IsMarkovRateMatrix (α t))
  (hm₀_nonneg : ∀ (i : ι), 0 ≤ m₀ i)
  (hFenchel :
    ∀ t ∈ Set.Icc 0 T,
      ∀ (i : ι),
        0 ≤
          H t i (MFG.FiniteState.stateDiff (u t) i) + L t i (α t i) +
            ∑ j, α t i j * MFG.FiniteState.stateDiff (u t) i j)
  (hCostInt : IntervalIntegrable (fun t => ∑ i, m t i * L t i (α t i)) MeasureTheory.volume 0 T) :
  ∑ i, m₀ i * u 0 i ≤ (∫ (t : ℝ) in 0..T, ∑ i, m t i * L t i (α t i)) + ∑ i, m T i * u T i
```

**Proof record:** [[Continuous-Time-Verification-Lower-Bound.proof]]

## Lean dependencies

- [[Finite-State-Difference-Vector]]
- [[Finite-State-Kolmogorov-Solution]]
- [[Markov-Transition-Rate-Matrix]]
<!-- generated:end -->
