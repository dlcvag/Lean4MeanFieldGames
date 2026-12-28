---
type: "theorem"
title: "Brownian motion and balls: exit time, recurrence and transience"
summary: "Brownian motion in ℝⁿ started at a point a of the ball of radius R around 0 leaves it almost surely, after the expected time (R² - |a|²)/n. Started at a point a with |a| > R, it hits the ball almost surely if n = 2, and with probability (|a|/R)^(2-n) < 1 if n > 2: Brownian motion is recurrent in the plane and transient in higher dimensions (Øksendal, Example 7.4.2)."
tags: ["analysis", "stochastic", "brownian-motion", "first-exit-time", "recurrence", "transience", "diffusion", "oksendal"]
aliases: ["Oksendal Example 7.4.2", "Oksendal (7.4.2)", "Oksendal (7.4.5)", "expected exit time of Brownian motion from a ball", "recurrence of planar Brownian motion", "transience of Brownian motion"]
lean: ["AnalysisBase.Stochastic.ae_firstExitTime_ball_add_brownian_ne_top", "AnalysisBase.Stochastic.lintegral_firstExitTime_ball_add_brownian", "AnalysisBase.Stochastic.ae_exists_add_brownian_mem_ball", "AnalysisBase.Stochastic.measure_exists_add_brownian_mem_ball"]
challenge: "Challenges.AnalysisBase.Stochastic.BrownianMotionBall"
task: "OKSENDAL-BROWNIAN-MOTION-BALL"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $B$ be an $n$-dimensional Brownian motion for a filtration on $(\Omega,P)$ ([[Filtered-Brownian-Motion-Multidim]]), jointly measurable in $(t,\omega)$, with almost every path continuous. The Brownian motion started at $a\in\mathbb R^n$ is the process $a+B_t$. Let $K=\{x\in\mathbb R^n\,;\,|x|\lt R\}$, and let $\tau_K=\inf\{t>0\,;\,a+B_t\notin K\}$ ([[First-Exit-Time]]).

1. Let $n\ge1$ and $|a|\lt R$. Then $\tau_K\lt\infty$ almost surely.
2. Let $n\ge1$ and $|a|\lt R$. Then
$$E[\tau_K]=\frac1n\big(R^2-|a|^2\big).\qquad(7.4.2)$$
3. **Recurrence.** Let $n=2$ and $|a|>R>0$. Then $P(a+B_t\in K\text{ for some }t>0)=1$. (7.4.5)
4. **Transience.** Let $n>2$ and $|a|>R>0$. Then
$$P(a+B_t\in K\text{ for some }t>0)=\Big(\frac{|a|}R\Big)^{2-n}\lt1.$$

## Why it matters

It is the first use of Dynkin's formula ([[Dynkin-Formula]]), and the model for all later ones: a function with $\frac12\Delta f=1$ gives an expected exit time, and a harmonic function gives a hitting probability. The change of behaviour between $n=2$ and $n>2$ is the one of the fundamental solution of the Laplace equation, $\log|x|$ or $|x|^{2-n}$.

## Proof idea

1. *Exit.* Let $X_t=a+B_t$, which is the diffusion $dX=dB$, with $L=\frac12\Delta$. Let $f(x)=|x|^2$, so that $Lf=n$. For $\tau_k=\min(k,\tau_K)$, Dynkin's formula gives $E[|X_{\tau_k}|^2]=|a|^2+n\,E[\tau_k]$. The left side is at most $R^2$, so $E[\tau_k]\le\frac1n(R^2-|a|^2)$ for every $k$. By monotone convergence $E[\tau_K]\lt\infty$. Then the formula holds at $\tau_K$ itself, where $|X_{\tau_K}|=R$.
2. *The annulus.* Let $R\lt|a|\lt\rho$, and let $\alpha$ be the first exit time from $\{R\lt|x|\lt\rho\}$, which has a finite expectation by 1. Let $f(x)=-\log|x|$ if $n=2$ and $f(x)=|x|^{2-n}$ if $n>2$. It is harmonic away from $0$, so $E[f(X_\alpha)]=f(a)$ (7.4.3). With $p=P(|X_\alpha|=R)$ and $q=1-p=P(|X_\alpha|=\rho)$, this is
$$-p\log R-q\log\rho=-\log|a|\quad(n=2),\qquad p\,R^{2-n}+q\,\rho^{2-n}=|a|^{2-n}\quad(n>2).$$
3. *The limit $\rho\to\infty$.* If $n=2$ then $q\to0$, so $X$ reaches the sphere of radius $R$ almost surely. If $n>2$ then $p\to(|a|/R)^{2-n}$. The events $\{|X_\alpha|=R\}$ increase to the event that $X$ reaches the sphere of radius $R$, since a continuous path is bounded on a bounded time interval.
4. *From the sphere to the open ball.* Use 3 for radii smaller than $R$, and let them increase to $R$.

## Fidelity

Øksendal (6th edition), Example 7.4.2, printed pp. 127 to 128: let $B=(B_1,\ldots,B_n)$ be a Brownian motion in $\mathbb R^n$, $n\ge1$, and $K=K_R=\{x\in\mathbb R^n;|x|\lt R\}$. Started at $a$ with $|a|\lt R$, it leaves $K$ at a time $\tau_K$ that is finite a.s., with $E^a[\tau_K]=\frac1n(R^2-|a|^2)$ (7.4.2). Started at $b$ with $|b|>R$, for $n\ge2$, let $T_K=\inf\{t>0;B_t\in K\}$ be the time it first hits $K$. In $\mathbb R^2$, $P^b[T_K\lt\infty]=1$ (7.4.5): Brownian motion is recurrent. For $n>2$, $P^b[T_K\lt\infty]=\big(\frac{|b|}R\big)^{2-n}$: it is transient. Differences, all deliberate and to be confirmed by the owner:

- *The starting point* is $a$ in all four parts (the book writes $b$ in the last two), and $P^a$ is the law of $a+B_t$.
- *$T_K\lt\infty$* is written out: $a+B_t\in K$ for some $t>0$.
- *$R>0$* is asked in 3 and 4. In the book it is implied, since $R$ is the radius of a ball. In 1 and 2 it follows from $|a|\lt R$.
- *$E[\tau_K]$* is the lower Lebesgue integral of $\tau_K$, with values in $[0,\infty]$, so 2 says that it is finite.
- *The formulas (7.4.3) and (7.4.4)* are steps of the proof, and are not targets. The book's annuli have the outer radius $2^kR$.
- *The limit.* The book's $p_k$ is the probability that $B$ reaches the sphere $|x|=R$ before the sphere $|x|=2^kR$. That its limit is $P^b[T_K\lt\infty]$ for the open ball $K$ needs step 4, which the book does not mention.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.BrownianMotionBall`

**Lean:** `AnalysisBase.Stochastic.ae_firstExitTime_ball_add_brownian_ne_top`, in `AnalysisBase.Stochastic.BrownianMotionBall`

```lean
AnalysisBase.Stochastic.ae_firstExitTime_ball_add_brownian_ne_top.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {n : ℕ} (hn : 0 < n) {B : NNReal → Ω → EuclideanSpace ℝ (Fin n)}
  {ℱ : MeasureTheory.Filtration NNReal mΩ} {P : MeasureTheory.Measure Ω}
  (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianMotion B ℱ P)
  (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ (ω : Ω) ∂P, Continuous fun t => B t ω)
  {a : EuclideanSpace ℝ (Fin n)} {R : ℝ} (ha : ‖a‖ < R) :
  ∀ᵐ (ω : Ω) ∂P, (AnalysisBase.Stochastic.firstExitTime (Metric.ball 0 R) 0 fun t => a + B t ω) ≠ ⊤
```

**Proof record:** [[Brownian-Motion-Ball.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion-Multidim]]
- [[First-Exit-Time]]
<!-- generated:end -->
