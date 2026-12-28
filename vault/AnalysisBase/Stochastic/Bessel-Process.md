---
type: "theorem"
title: "The Bessel process: the norm of an n-dimensional Brownian motion, $n \\ge 2$, is an Itô process"
summary: "For an n-dimensional Brownian motion B for a filtration, n ≥ 2, started at 0, jointly measurable with almost every path continuous, R = |B| is the Itô process dR = Σᵢ (Bᵢ/R) dBᵢ + (n − 1)/(2R) dt (Øksendal, Example 4.2.2)."
tags: ["analysis", "stochastic", "brownian-motion", "ito-process", "ito-formula", "oksendal"]
aliases: ["Oksendal Example 4.2.2", "Bessel process", "Itô formula for the norm of Brownian motion"]
lean: ["AnalysisBase.Stochastic.isItoProcessMultidim_bessel"]
challenge: "Challenges.AnalysisBase.Stochastic.BesselProcess"
task: "OKSENDAL-BESSEL-PROCESS"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $n\ge2$, and let $B=(B_1,\dots,B_n)$ be an $n$-dimensional Brownian motion for a filtration $(\mathcal F_t)_{t\ge0}$, started at $0$ ([[Filtered-Brownian-Motion-Multidim]]), with $(t,\omega)\mapsto B_t(\omega)$ jointly measurable and almost every path continuous. Let
$$R_t=|B_t|=\bigl(B_1(t)^2+\dots+B_n(t)^2\bigr)^{1/2}.$$
Then $R$ is an Itô process against the $n$ coordinates of $B$ ([[Ito-Process-Multidim]], with values in $\mathbb R^1$):
$$dR=\sum_{i=1}^n\frac{B_i}{R}\,dB_i+\frac{n-1}{2R}\,dt .$$
That is, each $B_i/R$ is in the class $\mathcal W$ of [[Ito-Class-W]] on every interval $[0,T]$; the drift $(n-1)/(2R)$ is jointly measurable, adapted, and satisfies (4.1.5), $\int_0^t ds/R_s<\infty$ for all $t\ge0$, almost surely; and for each $t\ge0$, almost surely,
$$R_t=R_0+\int_0^t\frac{n-1}{2R_s}\,ds+\sum_{i=1}^n\int_0^t\frac{B_i(s)}{R_s}\,dB_i(s),$$
with the integrals of [[Ito-Integral-W]].

## Why it matters

$R$ is the $n$-dimensional Bessel process. It is the standard example of Itô's formula applied to a function, $|x|$, that is not $C^2$ at the origin, where the drift $(n-1)/(2R)$ is unbounded. The book returns to it in Example 8.4.1, where $\sum_i\int B_i/|B|\,dB_i$ is shown to be a one-dimensional Brownian motion, so that $R$ solves $dR=\frac{n-1}{2R}\,dt+d\tilde B$ and is an Itô diffusion whose generator is the Bessel operator $\frac12f''+\frac{n-1}{2x}f'$.

## Proof idea

The book argues that $B$ never hits the origin, almost surely when $n\ge2$ (Exercise 9.7), so that "Itô's formula still works". The proof here takes another route, with no hitting argument. It smooths $|x|$ as $g_\delta(x)=\sqrt{|x|^2+\delta^2}$, which is $C^\infty$, with $\partial_ig_\delta=x_i/g_\delta$ and $\frac12\Delta g_\delta=\frac{n-1}{2g_\delta}+\frac{\delta^2}{2g_\delta^3}$. The general Itô formula ([[Ito-Formula-Multidim]]) with $X=B$, drift $0$ and the identity matrix as diffusion gives
$$g_\delta(B_t)=g_\delta(B_0)+\int_0^t\Bigl(\frac{n-1}{2g_\delta(B_s)}+\frac{\delta^2}{2g_\delta(B_s)^3}\Bigr)ds+\sum_i\int_0^t\frac{B_i}{g_\delta(B)}\,dB_i ,$$
and $\delta\to0$ along $\delta=1/(k+1)$. The one new estimate, and the only place where $n\ge2$ enters, is
$$E\int_0^t\frac{ds}{|B_s|}<\infty .$$
Since $|x|\ge\sqrt{2|x_1||x_2|}$ and the coordinates are independent, $E[1/|B_s|]\le\bigl(E|B_1(s)|^{-1/2}\bigr)^2=c\,s^{-1/2}$, which is integrable on $[0,t]$. This bound gives (4.1.5), shows that $B_s(\omega)\ne0$ for almost every $(s,\omega)$, and provides a dominating function: the drift converges path by path by dominated convergence, since both of its terms are at most a multiple of $1/|B_s|$; the integrands satisfy $|B_i/g_\delta(B)-B_i/|B||\le2$ and converge where $B_s\ne0$, so the stochastic integrals converge in probability by the continuity of the integral on $\mathcal W$, and almost surely along a subsequence.

## Fidelity

Øksendal (6th edition), Example 4.2.2, printed p. 49, takes a Brownian motion $B$ in $\mathbb R^n$ with $n\ge2$ and its distance to the origin, $R=|B|=(B_1^2+\dots+B_n^2)^{1/2}$. The function $|x|$ fails to be $C^2$ only at the origin, which $B$ almost surely never hits (Exercise 9.7), so the book applies Itô's formula and gets $dR=\sum_{i=1}^n\frac{B_idB_i}{R}+\frac{n-1}{2R}dt$. The name comes from the generator of $R$, the Bessel operator $Af(x)=\frac12f''(x)+\frac{n-1}{2x}f'(x)$ (Example 8.4.1). Differences, all deliberate and to be confirmed by the owner:

- $B$ starts at $0$, as [[Filtered-Brownian-Motion-Multidim]] does; the book doesn't say where $B$ starts. Then $R_0=0$, the book's "$B_t$ never hits the origin" holds for $t>0$ (Exercise 9.7 a)), and the drift $(n-1)/(2R)$ is unbounded near $t=0$ but satisfies (4.1.5). A start $x\ne0$ is not covered.
- $B$ is jointly measurable with almost every path continuous, the book's convention from p. 15 on, as in [[Ito-Formula-Multidim]].
- $R$ is a process in $\mathbb R^1$, since [[Ito-Process-Multidim]] is stated for processes in $\mathbb R^p$; its one coordinate is $|B|$. The differential form is read as that note reads (4.2.1): in integrated form, almost surely for each $t$.
- Where $B_t(\omega)=0$, the quotients $B_i/R$ and $(n-1)/(2R)$ take Lean's value $0$. The set of $(t,\omega)$ where $B_t(\omega)=0$ is null for $dt\otimes P$, as the proof shows, so no integral in the statement depends on those values. The statement keeps the book's $n\ge2$: for $n=1$ it would be false, since then it says $|B_t|=\int_0^t\operatorname{sign}(B_s)\,dB_s$, while Tanaka's formula adds the local time of $B$ at $0$, which is positive for $t>0$.
- That $B$ never hits the origin (Exercise 9.7) is not formalized, and the proof doesn't use it. The remark on the generator and the Bessel operator (Chapter 7), and Example 8.4.1, are left out.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.BesselProcess`

**Lean:** `AnalysisBase.Stochastic.isItoProcessMultidim_bessel`, in `AnalysisBase.Stochastic.BesselProcess`

```lean
AnalysisBase.Stochastic.isItoProcessMultidim_bessel.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  {n : ℕ} {B : NNReal → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  {P : MeasureTheory.Measure Ω} (hn : 2 ≤ n)
  (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianMotion B ℱ P)
  (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ (ω : Ω) ∂P, Continuous fun t => B t ω)
  {R : NNReal → Ω → EuclideanSpace ℝ (Fin 1)}
  (hR : ∀ (t : NNReal) (ω : Ω), (R t ω).ofLp 0 = ‖B t ω‖) :
  AnalysisBase.Stochastic.IsItoProcessMultidim R (fun x t ω => (↑n - 1) / (2 * ‖B t ω‖))
    (fun x i t ω => (B t ω).ofLp i / ‖B t ω‖) B ℱ P
```

**Proof record:** [[Bessel-Process.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion-Multidim]]
- [[Ito-Process-Multidim]]
<!-- generated:end -->
