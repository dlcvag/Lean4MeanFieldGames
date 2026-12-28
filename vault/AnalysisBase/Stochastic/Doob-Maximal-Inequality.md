---
type: "theorem"
title: "Doob's martingale inequality for continuous martingales"
summary: "For a martingale M in ℝⁿ with almost surely continuous paths, p ≥ 1, T ≥ 0 and λ > 0, P[sup_{0≤t≤T} |M_t| ≥ λ] ≤ λ^{-p} E[|M_T|^p]."
tags: ["analysis", "stochastic", "martingale", "oksendal"]
aliases: ["Oksendal Theorem 3.2.4", "Doob's maximal inequality", "Doob's martingale inequality"]
lean: ["AnalysisBase.Stochastic.doob_maximal_ineq"]
challenge: "Challenges.AnalysisBase.Stochastic.DoobMaximal"
task: "OKSENDAL-DOOB-MAXIMAL-INEQUALITY"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$, and let $M=(M_t)_{t\ge0}$ be a martingale with values in $\mathbb R^n$ with respect to $(\mathcal F_t)$ and $P$ such that $t\mapsto M_t(\omega)$ is continuous for almost every $\omega$. Then for all $p\ge1$, $T\ge0$ and $\lambda>0$,
$$
P\Bigl[\sup_{0\le t\le T}|M_t|\ge\lambda\Bigr]\le\frac1{\lambda^p}\,E\bigl[|M_T|^p\bigr].
$$
The supremum and the expectation are taken in $[0,\infty]$, so the inequality also holds, trivially, when $E[|M_T|^p]=\infty$.

## Why it matters

Øksendal uses it to prove that the Itô integral $t\mapsto\int_0^tf\,dB$ has a continuous version (Theorem 3.2.5): the integrals of elementary approximations are continuous martingales, and the inequality with $p=2$ turns the Itô isometry into uniform convergence in $t$ along a subsequence.

## Proof idea

For $t\le T$ the process $|M_t|^p$ is a submartingale: by the conditional Jensen inequality for the convex function $x\mapsto|x|^p$ (Mathlib's `Integrable.norm_condExp_rpow_le`), $|M_s|^p=|E[M_t\mid\mathcal F_s]|^p\le E[|M_t|^p\mid\mathcal F_s]$ for $s\le t\le T$, and each $|M_t|^p$ is integrable once $|M_T|^p$ is. Along finitely many times $0\le t_0<\dots<t_k=T$, Doob's discrete maximal inequality (Mathlib's `maximal_ineq`) gives $\lambda^pP[\max_j|M_{t_j}|\ge\lambda]\le E[|M_T|^p]$. Take the times in a dense countable subset of $[0,T]$ containing $T$, increasing: for almost every $\omega$ the path is continuous, so the supremum over $[0,T]$ is the supremum over that set, and the events increase to the event over the whole set. To pass from $\ge$ in the finite maxima to $\ge$ in the supremum, apply the bound to every $\lambda'<\lambda$ and let $\lambda'\uparrow\lambda$.

## Fidelity

Øksendal (6th edition), Theorem 3.2.4, printed p. 31: Doob's inequality, for a martingale $M_t$ with a.s. continuous paths: $P[\sup_{0\le t\le T}|M_t|\ge\lambda]\le\frac1{\lambda^p}\cdot E[|M_T|^p]$ for all $p\ge1$, $T\ge0$ and $\lambda>0$. Martingales are those of Definition 3.2.2, $n$-dimensional, with respect to a filtration $\{\mathcal M_t\}$. The Lean statement is `doob_maximal_ineq (hM : Martingale M ℱ P) (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) (hp : 1 ≤ p) (T : ℝ≥0) (hε : 0 < ε) : P {ω | ENNReal.ofReal ε ≤ ⨆ t ∈ Set.Icc 0 T, ‖M t ω‖ₑ} ≤ ENNReal.ofReal (1 / ε ^ p) * ∫⁻ ω, ‖M T ω‖ₑ ^ p ∂P`, with `M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)` and `[IsProbabilityMeasure P]`. Differences, all deliberate:

- The book's $\lambda$ is written `ε`, since `λ` is a keyword of Lean.
- The supremum $\sup_{0\le t\le T}|M_t|$ is taken in $[0,\infty]$, with `‖·‖ₑ` the Euclidean norm as an element of $[0,\infty]$, so it is defined for every $\omega$, even where the path is not continuous. The expectation $E[|M_T|^p]$ is the lower Lebesgue integral `∫⁻`, which is $+\infty$ when $|M_T|^p$ is not integrable; the book's inequality is then trivial, and the statement covers that case without an integrability hypothesis.
- The event need not be measurable, since the supremum is over uncountably many times; `P` of it is then its outer measure, which the statement bounds. Where the path is continuous the event is that of the supremum over a countable dense set, so it differs from a measurable event by a null set.
- The martingale is Mathlib's `Martingale`: strongly adapted, which for processes in $\mathbb R^n$ is Definition 3.2.2 (i), and $E[M_t\mid\mathcal F_s]=M_s$ almost everywhere for $s\le t$, which is (iii) with the letters swapped. Integrability, (ii), follows (`Martingale.integrable`).
- $P$ is a probability measure, as Øksendal's $P$; $T\ge0$ is built into the time axis $\mathbb R_{\ge0}$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.DoobMaximal`

**Lean:** `AnalysisBase.Stochastic.doob_maximal_ineq`, in `AnalysisBase.Stochastic.DoobMaximal`

```lean
AnalysisBase.Stochastic.doob_maximal_ineq.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω} {n : ℕ}
  {M : NNReal → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
  (hM : MeasureTheory.Martingale M ℱ P) (hcont : ∀ᵐ (ω : Ω) ∂P, Continuous fun t => M t ω) {p : ℝ}
  (hp : 1 ≤ p) (T : NNReal) {ε : ℝ} (hε : 0 < ε) :
  P {ω | ENNReal.ofReal ε ≤ ⨆ t ∈ Set.Icc 0 T, ‖M t ω‖ₑ} ≤
    ENNReal.ofReal (1 / ε ^ p) * ∫⁻ (ω : Ω), ‖M T ω‖ₑ ^ p ∂P
```

**Proof record:** [[Doob-Maximal-Inequality.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
