---
type: "theorem"
title: "Riemann sums of Brownian motion at the left and right points"
summary: "For a real Brownian motion B and the dyadic points t_j = min(j 2^-n, T) of [0, T], the sums of B_{j 2^-n}(B_{t_{j+1}} − B_{t_j}) at the left points have mean 0, and the sums of B_{(j+1) 2^-n}(B_{t_{j+1}} − B_{t_j}) at the right points have mean T, however large n is (Øksendal, Example 3.1.1)."
tags: ["analysis", "stochastic", "brownian-motion", "ito-integral", "oksendal"]
aliases: ["Oksendal Example 3.1.1", "left and right Riemann sums of Brownian motion", "evaluation point of the stochastic integral"]
lean: ["AnalysisBase.Stochastic.integral_sum_left_mul_inc_dyadic", "AnalysisBase.Stochastic.integral_sum_right_mul_inc_dyadic"]
challenge: "Challenges.AnalysisBase.Stochastic.BrownianRiemannSums"
task: "OKSENDAL-BROWNIAN-RIEMANN-SUMS"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space and $B$ a real pre-Brownian motion under $P$, a process whose finite-dimensional laws are those of Brownian motion started at $0$ ([[Brownian-Motion-Covariance]]). Let $T\ge0$, $n\in\mathbb N$, and let $t_j=\min(j2^{-n},T)$ for $j\in\mathbb N$. Then for every $N\in\mathbb N$
$$E\Big[\sum_{j=0}^{N-1}B_{j2^{-n}}\,(B_{t_{j+1}}-B_{t_j})\Big]=0,$$
and for every $N$ with $T\le N2^{-n}$
$$E\Big[\sum_{j=0}^{N-1}B_{(j+1)2^{-n}}\,(B_{t_{j+1}}-B_{t_j})\Big]=T.$$

## Why it matters

The two sums are the integrals (3.1.8) over $[0,T]$ of the step processes $\varphi_1=\sum_jB_{j2^{-n}}\mathcal X_{[j2^{-n},(j+1)2^{-n})}$ and $\varphi_2=\sum_jB_{(j+1)2^{-n}}\mathcal X_{[j2^{-n},(j+1)2^{-n})}$ ([[Elementary-Processes]]). Both look like good approximations of $f(t,\omega)=B_t(\omega)$, yet the means of their integrals differ by $T$ for every $n$, so they do not come close to each other. The paths of $B$ vary too much for a Riemann–Stieltjes integral, and the value depends on the point of each interval where the integrand is evaluated. Itô's choice is the left point, which makes the integrand adapted; with it, $\int_0^tB\,dB=\tfrac12B_t^2-\tfrac12t$ ([[Ito-Integral-Brownian]]).

## Proof idea

The covariance of $B$ is $E[B_sB_t]=\min(s,t)$ and its mean is $0$ ([[Brownian-Motion-Covariance]]), so for all times $u,s,t$
$$E[B_u(B_t-B_s)]=\min(u,t)-\min(u,s).$$
At the left points $u=j2^{-n}$, and $\min(u,t_{j+1})=\min(u,t_j)=t_j$, so each term has mean $0$. At the right points $u=(j+1)2^{-n}\ge t_{j+1}\ge t_j$, so the $j$-th term has mean $t_{j+1}-t_j$, and the sum telescopes to $t_N-t_0=\min(N2^{-n},T)-0=T$. Each term is integrable, as a product of two square integrable variables.

## Fidelity

Øksendal (6th edition), Example 3.1.1, printed pp. 23–24: "Choose $\varphi_1(t,\omega)=\sum_{j\ge0}B_{j\cdot2^{-n}}(\omega)\cdot\mathcal X_{[j\cdot2^{-n},(j+1)2^{-n})}(t)$, $\varphi_2(t,\omega)=\sum_{j\ge0}B_{(j+1)2^{-n}}(\omega)\cdot\mathcal X_{[j\cdot2^{-n},(j+1)2^{-n})}(t)$. Then $E[\int_0^T\varphi_1(t,\omega)dB_t(\omega)]=\sum_{j\ge0}E[B_{t_j}(B_{t_{j+1}}-B_{t_j})]=0$, since $\{B_t\}$ has independent increments. But $E[\int_0^T\varphi_2(t,\omega)dB_t(\omega)]=\sum_{j\ge0}E[B_{t_{j+1}}\cdot(B_{t_{j+1}}-B_{t_j})]=\sum_{j\ge0}E[(B_{t_{j+1}}-B_{t_j})^2]=T$, by (2.2.10)." Here $t_j=t_j^{(n)}$ are the points of (3.1.8) with $S=0$, so $t_j=\min(j2^{-n},T)$. The Lean statements are `integral_sum_left_mul_inc_dyadic (hB : IsPreBrownianReal B P) (T : ℝ≥0) (n N : ℕ)` and `integral_sum_right_mul_inc_dyadic … (hN : T ≤ (N : ℝ≥0) / 2 ^ n)`, whose conclusions are the two displays above, with `∫ ω, … ∂P` for $E$. Differences, all deliberate:

- $B$ is Mathlib's real pre-Brownian motion `IsPreBrownianReal`, whose laws are those of Brownian motion started at $0$, the book's $P=P^0$ in this example. Only the laws are used, not the continuity of paths, so the statements cover a Brownian motion.
- The book's sums over $j\ge0$ are finite: when $j2^{-n}\ge T$, $t_j=t_{j+1}=T$ and the term is $0$ for every $\omega$. The left sums are stated for every $N$, and the right sums for every $N$ with $N2^{-n}\ge T$, which includes every nonzero term.
- The coefficient of the $j$-th interval is the one of $\varphi_1$ or $\varphi_2$, $B_{j2^{-n}}$ or $B_{(j+1)2^{-n}}$, as the integral (3.1.8) has it. The book's middle expressions write $B_{t_j}$ and $B_{t_{j+1}}$, which differ from these only on intervals that $T$ cuts or leaves out, and the means are the same: on the interval containing $T$, $E[B_u(B_T-B_{t_j})]=T-t_j$ for every $u\ge T$.
- The coefficients $B_{j2^{-n}}$ are not bounded, so $\varphi_1$ and $\varphi_2$ are not elementary processes in the sense of [[Elementary-Processes]], whose coefficients are bounded, and $\varphi_2$ is not adapted. The statements are about the sums (3.1.8) themselves, the book's computation, and involve no Itô integral.
- The book derives the mean $0$ from independent increments and the mean $T$ from (2.2.10). The proof uses the covariance $\min(s,t)$, which gives both.
- Each term is integrable (`integrable_eval_mul_sub_eval`), so neither expectation is the value `0` that the Bochner integral gives a non-integrable function.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.BrownianRiemannSums`

**Lean:** `AnalysisBase.Stochastic.integral_sum_left_mul_inc_dyadic`, in `AnalysisBase.Stochastic.BrownianRiemannSums`

```lean
AnalysisBase.Stochastic.integral_sum_left_mul_inc_dyadic.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {B : NNReal → Ω → ℝ} {P : MeasureTheory.Measure Ω}
  (hB : ProbabilityTheory.IsPreBrownianReal B P) (T : NNReal) (n N : ℕ) :
  ∫ (ω : Ω),
      ∑ j ∈ Finset.range N,
        B (↑j / 2 ^ n) ω * (B (min (↑(j + 1) / 2 ^ n) T) ω - B (min (↑j / 2 ^ n) T) ω) ∂P =
    0
```

**Proof record:** [[Brownian-Riemann-Sums.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
