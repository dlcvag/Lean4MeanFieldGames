---
type: "theorem"
title: "The law of the iterated logarithm"
summary: "For a real Brownian motion, limsup of B_t / √(2t log log t) as t → ∞ equals 1 almost surely."
tags: ["analysis", "stochastic", "brownian-motion", "iterated-logarithm", "oksendal"]
aliases: ["Oksendal Theorem 5.1.2", "Law of the iterated logarithm for Brownian motion", "Khinchin's law of the iterated logarithm"]
lean: ["AnalysisBase.Stochastic.ae_limsup_div_sqrt_two_mul_log_log_eq_one"]
challenge: "Challenges.AnalysisBase.Stochastic.IteratedLogarithm"
task: "OKSENDAL-ITERATED-LOGARITHM"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a probability space and $B=(B_t)_{t\ge0}$ a real Brownian motion started at $0$ (the finite-dimensional laws of Brownian motion, and almost surely continuous paths), with each $B_t$ measurable. Then
$$
\limsup_{t\to\infty}\frac{B_t}{\sqrt{2t\log\log t}}=1\qquad\text{almost surely.}
$$
Equivalently, for almost every $\omega$ and every $\varepsilon>0$, $B_t(\omega)\le(1+\varepsilon)\sqrt{2t\log\log t}$ for all large $t$, and $B_t(\omega)\ge(1-\varepsilon)\sqrt{2t\log\log t}$ for arbitrarily large $t$.

## Why it matters

Øksendal uses it to describe the long-time behaviour of the geometric Brownian motion $N_t=N_0\exp((r-\frac12\alpha^2)t+\alpha B_t)$ of [[Geometric-Brownian-Motion]] ([[Geometric-Brownian-Motion-Asymptotics]]): it tends to $\infty$, to $0$, or oscillates between arbitrarily large and small values according to the sign of $r-\frac12\alpha^2$ (Example 5.1.1, (i)–(iii)), since $B_t/t\to0$ while $B_t$ reaches $\pm\sqrt{2t\log\log t}$ infinitely often.

## Proof idea

The book gives no proof; it refers to Lamperti (1977, §22). Write $h(t)=\sqrt{2t\log\log t}$. The proof follows the classical route.

1. *Upper bound* (`IteratedLogarithmUpper.lean`). The filtration is the natural one of $B$, for which $B$ is a Brownian motion. For $c>0$, $Z_t=\exp(cB_t-\frac12c^2t)$ is a martingale with $E[Z_t]=1$ (independent Gaussian increments, and the Gaussian moment generating function), continuous where $B$ is, and Doob's inequality ([[Doob-Maximal-Inequality]], $p=1$) gives $P(\exists s\le T,\ B_s\ge\frac12cs+\beta)\le e^{-c\beta}$ (`ExponentialMartingale.lean`). Fix $\theta>1$, put $t_k=\theta^k$, $M_k=\max(\log\log t_k,1)$, $H_k=\sqrt{2t_kM_k}$, and take $c=\theta H_k/t_k$, $\beta=\frac12H_k$, so that $c\beta=\theta M_k$ and the bound $e^{-\theta M_k}\le(k\log\theta)^{-\theta}$ is summable. By the first Borel–Cantelli lemma, almost surely $B_s<\theta H_k$ for all $s\le t_k$ and all large $k$. For $t_{k-1}\le t\le t_k$ and $t$ large, $H_k\le\theta h(t)$, so $B_t\le\theta^2h(t)$. The ratios $\theta=1+\frac1{m+1}$, countably many, give $B_t\le(1+\varepsilon)h(t)$ eventually, for every $\varepsilon>0$.
2. *Lower bound* (`IteratedLogarithmLower.lean`). It needs no continuity of the paths. Fix $M\ge2$, put $\theta=M^2$ and $\tau_k=\theta^k$. The increments $B_{\tau_{k+1}}-B_{\tau_k}$ are independent centred Gaussians with variance $v_k=\tau_{k+1}-\tau_k$. The density of $N(0,v)$ on $[a,a+v/a]$ gives $P(X\ge a)\ge\frac va(2\pi v)^{-1/2}e^{-3/2-a^2/(2v)}$ when $v\le a^2$ (`GaussianTail.lean`). With $a_k=(1-\frac1M)h(\tau_{k+1})$, $a_k^2/(2v_k)=q\log((k+1)\log\theta)$ with $q=\frac{M-1}{M+1}<1$, so the probabilities of the events $B_{\tau_{k+1}}-B_{\tau_k}\ge a_k$ are eventually at least $c/(k+1)$ for some $c>0$; their sum diverges, and by the second Borel–Cantelli lemma infinitely many of them occur, almost surely. Chernoff's bound $P(X\ge a)\le e^{-a^2/(2v)}$ for $-B_{\tau_k}$ gives $P(B_{\tau_k}\le-2h(\tau_k))\le(\log\tau_k)^{-4}\le k^{-4}$, so by the first Borel–Cantelli lemma $B_{\tau_k}>-2h(\tau_k)$ for all large $k$. Since $Mh(\tau_k)\le h(\tau_{k+1})$, $B_{\tau_{k+1}}\ge(1-\frac3M)h(\tau_{k+1})$ for infinitely many $k$. The values $M=n+2$, countably many, give every $\varepsilon>0$.
3. *The $\limsup$* (`IteratedLogarithm.lean`). A real function that is eventually at most $1+\varepsilon$ and frequently at least $1-\varepsilon$, for every $\varepsilon>0$, is eventually bounded above and frequently bounded below, so its `Filter.limsup` is $1$.

## Fidelity

Øksendal (6th edition), Theorem 5.1.2, printed p. 68: "(The law of iterated logarithm) $\limsup_{t\to\infty}\frac{B_t}{\sqrt{2t\log\log t}}=1$ a.s.", for "1-dimensional Brownian motion $B_t$". Differences, all deliberate:

- The Brownian motion is Mathlib's real Brownian motion started at $0$, as in the book's examples; for one started at $x$ the statement is the same, since $x/h(t)\to0$. Each $B_t$ is measurable, the book's convention for random variables.
- The $\limsup$ is Mathlib's `Filter.limsup` in $\mathbb R$, the infimum of the eventual upper bounds, which is $0$ by convention when there is none or when they are unbounded below. Its value $1$ rules out both cases, so the statement says exactly what the book's does.
- For $t\le e$, $\log\log t\le0$ or is undefined, and Lean's conventions give the quotient some value there; only large $t$ enter the $\limsup$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.IteratedLogarithm`

**Lean:** `AnalysisBase.Stochastic.ae_limsup_div_sqrt_two_mul_log_log_eq_one`, in `AnalysisBase.Stochastic.IteratedLogarithm`

```lean
AnalysisBase.Stochastic.ae_limsup_div_sqrt_two_mul_log_log_eq_one.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {P : MeasureTheory.Measure Ω} {B : NNReal → Ω → ℝ}
  (hB : ProbabilityTheory.IsBrownianReal B P) (hBm : ∀ (t : NNReal), Measurable (B t)) :
  ∀ᵐ (ω : Ω) ∂P,
    Filter.limsup (fun t => B t ω / √(2 * ↑t * Real.log (Real.log ↑t))) Filter.atTop = 1
```

**Proof record:** [[Iterated-Logarithm.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
