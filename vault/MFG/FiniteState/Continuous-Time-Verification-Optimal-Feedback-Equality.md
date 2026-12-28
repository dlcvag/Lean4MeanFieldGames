---
type: "theorem"
title: "Continuous-time Hamilton–Jacobi verification equality"
summary: "When the feedback transition rate matrix attains equality in the Legendre–Fenchel relation, the initial expected value equals the total expected cost."
tags: ["mfg", "finite-state", "control", "project-lemma"]
aliases: []
lean: ["MFG.FiniteState.verification_eq_cost_of_optimal_feedback"]
challenge: "Challenges.MFG.FiniteState.Verification"
sources: ["GPV", "gomesContinuousTimeFinite2013"]
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type, let $H, L : \mathbb{R} \to \iota \to (\iota \to \mathbb{R}) \to \mathbb{R}$, let $\alpha : \mathbb{R} \to \iota \to \iota \to \mathbb{R}$, let $m_0 : \iota \to \mathbb{R}$, let $T \in \mathbb{R}$ with $0 \le T$, and let $u, m : \mathbb{R} \to \iota \to \mathbb{R}$. Suppose that:
- for every $t \in [0, T]$ and every $i \in \iota$, the function $s \mapsto u_i(s)$ is differentiable within $[0, T]$ at $t$ with derivative $H_i(t, \Delta_i u(t))$, where $\Delta_i u(t)$ is the [[Finite-State-Difference-Vector|finite-state difference vector]];
- $m$ is a [[Finite-State-Kolmogorov-Solution|finite-state Kolmogorov solution]] on $[0, T]$ with rate family $\alpha$ and initial data $m_0$;
- $\alpha(t)$ is a [[Markov-Transition-Rate-Matrix|Markov transition rate matrix]] for every $t \in [0, T]$;
- for every $t \in [0, T]$ and every $i \in \iota$,
$$
H_i(t, \Delta_i u(t)) + L_i(t, \alpha_i(t)) + \sum_{j \in \iota} \alpha_{ij}(t) (\Delta_i u(t))_j = 0;
$$
- the running cost $t \mapsto \sum_{i \in \iota} m_i(t) L_i(t, \alpha_i(t))$ is interval integrable on $[0, T]$ with respect to Lebesgue measure.

Then
$$
\sum_{i \in \iota} m_{0,i} u_i(0)
  = \int_0^T \sum_{i \in \iota} m_i(t) L_i(t, \alpha_i(t)) \, dt
    + \sum_{i \in \iota} m_i(T) u_i(T).
$$

## Why it matters

Together with [[Continuous-Time-Verification-Lower-Bound]], this completes the continuous-time finite-state verification theorem: any Markov feedback control attaining equality in the Legendre–Fenchel relation is optimal and achieves expected cost $\sum_i m_{0,i} u_i(0)$.

## Proof idea

Differentiating $g_2(t) = \sum_i m_i(t) u_i(t)$ within $[0, T]$ and applying the [[Markov-Rate-Matrix-Weak-Generator-Identity|weak generator identity]] together with the Legendre–Fenchel equality gives $g_2'(t) = -\varphi(t)$, where $\varphi(t) = \sum_i m_i(t) L_i(t, \alpha_i(t))$, and $g_1(t) = -g_2(t)$ has derivative $\varphi(t)$. Applying Mathlib's fundamental-theorem inequality to both $g_1$ and $g_2$ on $[0, T]$ yields both directions of the equality without requiring continuity of $\varphi$.

## Fidelity

The arXiv preprint arXiv:1203.3173v1 of Gomes, Mohr and Souza (2013) was used for this note, so the section, result and page numbers below are those of the preprint and may differ from the published version. The statement is a project lemma: the sources do not print it. What the preprint proves is Theorem 1 (Section 2.5, printed p. 7), including that the feedback $\alpha^*(\Delta_i u,\theta,i)$ attains equality in the chain of inequalities in its proof, so the value function equals the cost of that feedback. The Lean theorem is a different, deterministic statement: for one given rate-matrix trajectory $\alpha(t)$ attaining the Legendre–Fenchel equality and one distribution $m$ solving the Kolmogorov equation, the $m_0$-averaged initial value equals the integrated running cost plus terminal term. It does not say that $\alpha$ is optimal among controls. Gomes, Pimentel and Voskanyan (2016), Section 1.1.1, Theorem 1.1, printed p. 11, is the continuous-state analogue and is context only. Nonnegativity of $m_0$ is not needed for the equality case.

Vacuity check: `IntervalIntegrable` is explicitly assumed so the Lebesgue integral is genuine; `HasDerivWithinAt` on `Icc 0 T` avoids `deriv = 0` vacuity; `0 ≤ T` ensures $[0, T]$ is nonempty. Omitted from challenges because `MFG.FiniteState.stateDiff`, `MFG.FiniteState.IsKolmogorovSolution`, and `MFG.FiniteState.IsMarkovRateMatrix` currently reside in `lean/MFG/FiniteState/Basic.lean` outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.FiniteState.Verification`

**Lean:** `MFG.FiniteState.verification_eq_cost_of_optimal_feedback`, in `MFG.FiniteState.Verification`

```lean
MFG.FiniteState.verification_eq_cost_of_optimal_feedback.{u_1} {ι : Type u_1} [Fintype ι]
  {H L : ℝ → ι → (ι → ℝ) → ℝ} {α : ℝ → ι → ι → ℝ} {m₀ : ι → ℝ} {T : ℝ} {u m : ℝ → ι → ℝ}
  (hT : 0 ≤ T)
  (hu :
    ∀ t ∈ Set.Icc 0 T,
      ∀ (i : ι),
        HasDerivWithinAt (fun s => u s i) (H t i (MFG.FiniteState.stateDiff (u t) i)) (Set.Icc 0 T)
          t)
  (hm : MFG.FiniteState.IsKolmogorovSolution α m₀ T m)
  (hα : ∀ t ∈ Set.Icc 0 T, MFG.FiniteState.IsMarkovRateMatrix (α t))
  (hFenchel_eq :
    ∀ t ∈ Set.Icc 0 T,
      ∀ (i : ι),
        H t i (MFG.FiniteState.stateDiff (u t) i) + L t i (α t i) +
            ∑ j, α t i j * MFG.FiniteState.stateDiff (u t) i j =
          0)
  (hCostInt : IntervalIntegrable (fun t => ∑ i, m t i * L t i (α t i)) MeasureTheory.volume 0 T) :
  ∑ i, m₀ i * u 0 i = (∫ (t : ℝ) in 0..T, ∑ i, m t i * L t i (α t i)) + ∑ i, m T i * u T i
```

**Proof record:** [[Continuous-Time-Verification-Optimal-Feedback-Equality.proof]]

## Lean dependencies

- [[Finite-State-Difference-Vector]]
- [[Finite-State-Kolmogorov-Solution]]
- [[Markov-Transition-Rate-Matrix]]
<!-- generated:end -->
