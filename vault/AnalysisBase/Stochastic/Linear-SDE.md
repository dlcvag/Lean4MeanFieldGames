---
type: "theorem"
title: "The linear stochastic differential equation of the electric circuit"
summary: "If X solves dX = AX dt + H(t) dt + K dB_t, with a one-dimensional Brownian motion B, then exp(-At)X(t) - X(0) = ∫_0^t exp(-As)H(s) ds + ∫_0^t exp(-As)K dB_s and X(t) = exp(At)[X(0) + exp(-At)KB_t + ∫_0^t exp(-As)[H(s) + AKB_s] ds], almost surely for each t (Øksendal, Example 5.1.3, (5.1.9)–(5.1.12))."
tags: ["analysis", "stochastic", "stochastic-differential-equation", "oksendal"]
aliases: ["Oksendal Example 5.1.3", "Oksendal (5.1.12)", "electric circuit with noise", "linear stochastic differential equation"]
lean: ["AnalysisBase.Stochastic.linear_sde_exp_neg_ae_eq", "AnalysisBase.Stochastic.linear_sde_ae_eq"]
challenge: "Challenges.AnalysisBase.Stochastic.LinearSDE"
task: "OKSENDAL-LINEAR-SDE"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $B$ be a one-dimensional Brownian motion for a filtration $(\mathcal F_t)$ ([[Filtered-Brownian-Motion-Multidim]], with $m=1$), with $(t,\omega)\mapsto B_t(\omega)$ jointly measurable and almost every path continuous. Let $A$ be an $n\times n$ real matrix, $H:[0,\infty)\to\mathbb R^n$ a function and $K\in\mathbb R^n$. Let $X$ be an $n$-dimensional Itô process ([[Ito-Process-Multidim]])
$$dX=AX\,dt+H(t)\,dt+K\,dB_t,\qquad(5.1.9)$$
jointly measurable, adapted and with almost every path continuous. Then for each $t\ge0$, almost surely,
$$\exp(-At)X(t)-X(0)=\int_0^t\exp(-As)H(s)\,ds+\int_0^t\exp(-As)K\,dB_s,$$
$$X(t)=\exp(At)\Big[X(0)+\exp(-At)KB_t+\int_0^t\exp(-As)\big[H(s)+AKB_s\big]\,ds\Big].\qquad(5.1.12)$$

The stochastic integral $\int_0^t\exp(-As)K\,dB_s$ is, in each coordinate, the integral (3.3.1) of [[Ito-Integral-W]]. The integrals in $ds$ over $[0,t]$ are taken with Lebesgue measure on $[0,t]$ as a measure on the time axis, as in [[Ito-Class]].

## Why it matters

It is the book's example of a system of stochastic differential equations solved explicitly: the charge $Q_t$ of an electric circuit with a noisy source, $LQ_t''+RQ_t'+\frac1CQ_t=G_t+\alpha W_t$, is the first coordinate of $X=(Q,Q')$, which solves (5.1.9) with
$$A=\begin{pmatrix}0&1\\-\frac1{CL}&-\frac RL\end{pmatrix},\qquad H(t)=\begin{pmatrix}0\\\frac1LG_t\end{pmatrix},\qquad K=\begin{pmatrix}0\\\frac\alpha L\end{pmatrix}.\qquad(5.1.10)$$
The method, an integrating factor and Itô's formula, solves every linear equation with additive noise.

## Proof idea

The general Itô formula ([[Ito-Formula-Multidim]]), applied to each coordinate of $g(t,x)=\exp(-At)x$, whose partial derivatives are $\partial_tg=-\exp(-At)Ax$, $\partial_ig=\exp(-At)e_i$ and $\partial_{ij}g=0$, makes $Y_t=\exp(-At)X_t$ an Itô process with drift $-\exp(-At)AX_t+\exp(-At)(AX_t+H(t))=\exp(-At)H(t)$ and diffusion $\exp(-At)K$; and $Y_0=X_0$. This is the first identity. Integration by parts ([[Ito-Integration-By-Parts]]) with the deterministic $f(s)=\exp(-As)K$, whose derivative is $-\exp(-As)AK$, gives $\int_0^t\exp(-As)K\,dB_s=\exp(-At)KB_t+\int_0^t\exp(-As)AKB_s\,ds$. The two time integrals are then added, which needs $H$ integrable on $[0,t]$: the hypotheses force it, since the drift $AX+H$ is integrable along almost every path and $AX$ is continuous. Multiplying by $\exp(At)$, with $\exp(At)\exp(-At)=I$, gives (5.1.12).

## Fidelity

Øksendal (6th edition), Example 5.1.3, printed pp. 68–69: Problem 2 of Chapter 1 is $LQ_t''+RQ_t'+\frac1CQ_t=F_t=G_t+\alpha W_t$ (5.1.7). For the vector $X=X(t,\omega)=\binom{X_1}{X_2}=\binom{Q_t}{Q_t'}$ it becomes $dX=dX(t)=AX(t)dt+H(t)dt+KdB_t$ (5.1.9), with the matrices of (5.1.10) and a one-dimensional Brownian motion $B_t$. After (5.1.11) and the 2-dimensional Itô formula: "$\exp(-At)X(t)-X(0)=\int_0^t\exp(-As)H(s)ds+\int_0^t\exp(-As)KdB_s$ or $X(t)=\exp(At)[X(0)+\exp(-At)KB_t+\int_0^t\exp(-As)[H(s)+AKB_s]ds]$ (5.1.12), by integration by parts (Theorem 4.1.5)." Differences, all deliberate and to be confirmed by the owner:

- The statements are for any dimension $n$, any matrix $A$, any function $H$ and any vector $K$, not only those of the circuit (5.1.10): the book's derivation doesn't use their form. $H$ is deterministic, as $G$ is in Problem 2 of Chapter 1 ("$F(t)=G(t)+$ noise"). Nothing is assumed of $H$ beyond what (5.1.9) gives: since $X$ is an Itô process with continuous paths, $H$ is measurable and integrable on each $[0,t]$.
- $B$ and $X$ have the properties that the general Itô formula ([[Ito-Formula-Multidim]]) asks: both jointly measurable with almost every path continuous, and $X$ adapted, the book's conventions for Itô processes. The book's $X(0)$ is the vector of initial values $(Q_0,I_0)$; here $X(0)$ is any random vector for which $X$ solves (5.1.9).
- $\exp$ is the exponential of a square matrix, $\sum_{n\ge0}F^n/n!$, as the book defines it. Matrix products are written as sums over coordinates, and each identity holds almost surely for each $t$ and each coordinate.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.LinearSDE`

**Lean:** `AnalysisBase.Stochastic.linear_sde_exp_neg_ae_eq`, in `AnalysisBase.Stochastic.LinearSDE`

```lean
AnalysisBase.Stochastic.linear_sde_exp_neg_ae_eq.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  {n : ℕ} {B : NNReal → Ω → EuclideanSpace ℝ (Fin 1)} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  {P : MeasureTheory.Measure Ω} (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianMotion B ℱ P)
  (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ (ω : Ω) ∂P, Continuous fun t => B t ω)
  (A : Matrix (Fin n) (Fin n) ℝ) (H : NNReal → Fin n → ℝ) (K : Fin n → ℝ)
  {X : NNReal → Ω → EuclideanSpace ℝ (Fin n)}
  (hX :
    AnalysisBase.Stochastic.IsItoProcessMultidim X
      (fun i t ω => ∑ j, A i j * (X t ω).ofLp j + H t i) (fun i x x_1 x_2 => K i) B ℱ P)
  (hXm : Measurable (Function.uncurry X)) (hXa : MeasureTheory.Adapted ℱ X)
  (hXc : ∀ᵐ (ω : Ω) ∂P, Continuous fun t => X t ω) (t : NNReal) (i : Fin n) :
  (fun ω => ∑ j, NormedSpace.exp (-↑t • A) i j * (X t ω).ofLp j - (X 0 ω).ofLp i) =ᵐ[P] fun ω =>
    ∫ (s : NNReal),
        ∑ j, NormedSpace.exp (-↑s • A) i j * H s j ∂AnalysisBase.Stochastic.timeVolume 0 t +
      AnalysisBase.Stochastic.itoIntegralW (fun s ω => (B s ω).ofLp 0) ℱ P 0 t
        (fun s x => ∑ j, NormedSpace.exp (-↑s • A) i j * K j) ω
```

**Proof record:** [[Linear-SDE.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion-Multidim]]
- [[Ito-Class]]
- [[Ito-Integral-W]]
- [[Ito-Process-Multidim]]
<!-- generated:end -->
