---
type: "theorem"
title: "The generator of an Itô diffusion is a second order differential operator"
summary: "If X is the Itô diffusion dX = b(X) dt + σ(X) dB with Lipschitz coefficients and f is C² with compact support, then f is in the domain of the generator A of X and A f = ∑ b_i ∂_i f + ½ ∑ (σ σᵀ)_{ij} ∂_ij f. For an Itô process Y = x + ∫ u ds + ∫ v dB and a stopping time τ with finite expectation, E[f(Y_τ)] = f(x) + E ∫_0^τ (∑ u_i ∂_i f(Y) + ½ ∑ (v vᵀ)_{ij} ∂_ij f(Y)) ds. The generator of Brownian motion is ½ Δ, and that of its graph is the heat operator (Øksendal, Lemma 7.3.2, Theorem 7.3.3, Examples 7.3.4 and 7.3.5)."
tags: ["analysis", "stochastic", "stochastic-differential-equation", "diffusion", "generator", "stopping-time", "brownian-motion", "oksendal"]
aliases: ["Oksendal Lemma 7.3.2", "Oksendal Theorem 7.3.3", "Oksendal (7.3.3)", "Oksendal Example 7.3.4", "Oksendal Example 7.3.5", "generator of Brownian motion", "heat operator as a generator"]
lean: ["AnalysisBase.Stochastic.HasGeneratorAt.unique", "AnalysisBase.Stochastic.integral_comp_stoppedValue_eq_of_isItoProcessMultidim", "AnalysisBase.Stochastic.hasGeneratorAt_of_isItoDiffusion", "AnalysisBase.Stochastic.isItoDiffusion_add_brownian", "AnalysisBase.Stochastic.hasGeneratorAt_add_brownian", "AnalysisBase.Stochastic.isItoDiffusion_graph_brownian", "AnalysisBase.Stochastic.hasGeneratorAt_graph_brownian"]
challenge: "Challenges.AnalysisBase.Stochastic.Generator"
task: "OKSENDAL-ITO-DIFFUSION-GENERATOR-FORMULA"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $B$ be an $m$-dimensional Brownian motion for a filtration $(\mathcal F_t)$ on $(\Omega,P)$ ([[Filtered-Brownian-Motion-Multidim]]), jointly measurable in $(t,\omega)$, with almost every path continuous. Let $C_0^2(\mathbb R^n)$ be the set of the $C^2$ functions $f:\mathbb R^n\to\mathbb R$ with compact support. The generator $A$ and the operator $L$ are those of [[Ito-Diffusion-Generator]].

1. (Definition 7.3.1.) There is at most one $a$ with $Af(x)=a$.
2. **Lemma 7.3.2.** Let $Y$ be the $n$-dimensional Itô process
$$Y_t=x+\int_0^tu(s,\omega)\,ds+\int_0^tv(s,\omega)\,dB_s,$$
jointly measurable, adapted to $(\mathcal F_t)$ and with almost every path continuous. Let $f\in C_0^2(\mathbb R^n)$, let $\tau$ be a stopping time with $E[\tau]\lt\infty$, and let $u(t,\omega)$ and $v(t,\omega)$ be bounded on the set of $(t,\omega)$ with $Y_t(\omega)$ in the support of $f$. Then
$$E[f(Y_\tau)]=f(x)+E\Big[\int_0^\tau\Big(\sum_iu_i(s,\omega)\frac{\partial f}{\partial x_i}(Y_s)+\frac12\sum_{i,j}(vv^T)_{ij}(s,\omega)\frac{\partial^2f}{\partial x_i\partial x_j}(Y_s)\Big)ds\Big].$$
3. **Theorem 7.3.3.** Let $X$ be the Itô diffusion $dX_t=b(X_t)\,dt+\sigma(X_t)\,dB_t$ started at $x$ ([[Ito-Diffusion]]). If $f\in C_0^2(\mathbb R^n)$, then $f\in\mathcal D_A(x)$ and
$$Af(x)=\sum_ib_i(x)\frac{\partial f}{\partial x_i}(x)+\frac12\sum_{i,j}(\sigma\sigma^T)_{ij}(x)\frac{\partial^2f}{\partial x_i\partial x_j}(x)=Lf(x).\qquad(7.3.3)$$
4. **Example 7.3.4.** Let $m=n$. The Brownian motion $x+B_t$ started at $x$ is the Itô diffusion with $b=0$ and $\sigma=I_n$, and for $f\in C_0^2(\mathbb R^n)$ its generator is $Af(x)=\frac12\Delta f(x)$.
5. **Example 7.3.5.** Let $m=1$ and $t_0,x_0\in\mathbb R$. The graph $X_t=(t_0+t,\ x_0+B_t)$ of Brownian motion is the Itô diffusion in $\mathbb R^2$ with $b=(1,0)$ and $\sigma=(0,1)^T$, and for $f=f(t,x)\in C_0^2(\mathbb R^2)$ its generator is the heat operator
$$Af(t_0,x_0)=\frac{\partial f}{\partial t}(t_0,x_0)+\frac12\frac{\partial^2f}{\partial x^2}(t_0,x_0).$$

Here $dt$ on $[S,T]$ is Lebesgue measure on $[S,T]$ as a measure on the time axis, as in [[Ito-Class]]. Here $Y$ is an $n$-dimensional Itô process in the sense of [[Ito-Process-Multidim]].

## Why it matters

The theorem turns questions on the expectations of a diffusion into questions on a differential operator, and back. Dynkin's formula (Section 7.4) is the lemma for a diffusion. By the examples, the Laplace equation belongs to Brownian motion and the heat equation to its graph.

## Proof idea

1. *Itô's formula.* For $f\in C_0^2$ let $K_s=\sum_iu_i\partial_if(Y_s)+\frac12\sum_{i,j}(vv^T)_{ij}\partial_{ij}f(Y_s)$. By [[Ito-Formula-Multidim]],
$$f(Y_t)=f(Y_0)+\int_0^tK_s\,ds+\sum_l\int_0^t\sum_iv_{il}\,\partial_if(Y_s)\,dB_l(s).\qquad(7.3.1)$$
The derivatives of $f$ vanish outside the support of $f$, so $K$ and the integrands against $B$ are bounded. The stochastic integrals are then martingales, so $M_t=f(Y_t)-\int_0^tK_s\,ds$ satisfies $\int_CM_t\,dP=\int_CM_s\,dP$ for $s\le t$ and $C\in\mathcal F_s$.
2. *Random times.* The book writes the stochastic integral up to $\tau$ as an integral with the factor $\mathcal X_{\{s\lt\tau\}}$. Here the property of $M$ passes from fixed times to $\tau$ instead, as in [[Ito-Diffusion-Strong-Markov-Property]]. For a fixed $T$, the process $D_t=M_T-M_{t\wedge T}$ is bounded, has continuous paths and has integral $0$ over every event of $\mathcal F_t$. So $E[D_\tau]=0$, which is $E[M_{\tau\wedge T}]=E[M_T]=f(x)$. As $T\to\infty$, dominated convergence gives the lemma, since $f$ is bounded and $|\int_0^{\tau\wedge T}K_s\,ds|\le C\tau$.
3. *The generator.* For a diffusion $K_s=Lf(X_s)$, and $Lf$ is continuous with compact support. At a fixed time $t$, $E[f(X_t)]-f(x)=E[\int_0^tLf(X_s)\,ds]$. Almost surely $X_s\to x$ as $s\to0$, so $\frac1t\int_0^tLf(X_s)\,ds\to Lf(x)$, and these averages are bounded by $\sup|Lf|$. So the expectations converge to $Lf(x)$.
4. *Examples.* $\int_0^t1\,dB=B_t$, so the two processes satisfy their equations, and (7.3.3) gives the generators.

## Fidelity

Øksendal (6th edition), Lemma 7.3.2, printed p. 124, is for an Itô process $Y_t^x(\omega)=x+\int_0^tu(s,\omega)ds+\int_0^tv(s,\omega)dB_s(\omega)$ in $\mathbb R^n$, with $B$ $m$-dimensional, a function $f\in C_0^2(\mathbb R^n)$ (that is, $C^2$ with compact support), and an $\{\mathcal F_t^{(m)}\}$-stopping time $\tau$ with $E^x[\tau]\lt\infty$. The coefficients $u$ and $v$ need to be bounded only at those $(t,\omega)$ for which $Y(t,\omega)$ lies in the support of $f$. The conclusion is $E^x[f(Y_\tau)]=f(x)+E^x\big[\int_0^\tau\big(\sum_iu_i(s,\omega)\frac{\partial f}{\partial x_i}(Y_s)+\frac12\sum_{i,j}(vv^T)_{i,j}(s,\omega)\frac{\partial^2f}{\partial x_i\partial x_j}(Y_s)\big)ds\big]$, with $E^x$ taken for the law $R^x$ of $Y_t$ started at $x$. Theorem 7.3.3, p. 126: for the diffusion $dX_t=b(X_t)dt+\sigma(X_t)dB_t$, every $f\in C_0^2(\mathbb R^n)$ is in $\mathcal D_A$, and $Af(x)=\sum_ib_i(x)\frac{\partial f}{\partial x_i}+\frac12\sum_{i,j}(\sigma\sigma^T)_{i,j}(x)\frac{\partial^2f}{\partial x_i\partial x_j}$ (7.3.3). Example 7.3.4, p. 126, takes $b=0$ and $\sigma=I_n$, so that $X=B$ and $A=\frac12\Delta$ on $C_0^2(\mathbb R^n)$. Example 7.3.5, pp. 126 to 127, takes a one-dimensional $B$ and $X=\binom{X_1}{X_2}$ with $dX_1=dt$, $X_1(0)=t_0$, $dX_2=dB$, $X_2(0)=x_0$. This $X$ traces the graph of $B$, and its generator is the heat operator, $Af=\frac{\partial f}{\partial t}+\frac12\frac{\partial^2f}{\partial x^2}$ for $f=f(t,x)$; the book prints $f\in C_0^2(\mathbb R^n)$ here. Differences, all deliberate and to be confirmed by the owner:

- *The filtration* is any one for which $B$ is an $m$-dimensional Brownian motion and the process is adapted. The book's $\mathcal F_t^{(m)}$, generated by $B$, is one instance.
- *The expectation $E^x$* is the expectation on the space where the process started at $x$ lives. The theorem is for one diffusion $X$ started at one point $x$. As $x$ is any point, $f\in\mathcal D_A$.
- *In Lemma 7.3.2*, $Y_0=x$ is asked almost surely. The integral of $K$ over $[0,\tau]$ is the integral against `timeVolume 0 (τ ω).untopA`, where `untopA` reads $\tau(\omega)$ as a number. On the null event where $\tau=\infty$ it has an arbitrary value. The joint measurability of $Y$ and $B$ is not in the book.
- *$E[\tau]\lt\infty$* is the lower Lebesgue integral of $\tau$, with values in $[0,\infty]$, so that $\tau=\infty$ on an event of positive probability is excluded.
- *In Example 7.3.4*, $\Delta$ is Mathlib's Laplace operator, which is $\sum_i\partial^2/\partial x_i^2$ for $C^2$ functions. The Brownian motion starts at $x$, as in the definition of $A$.
- *In Example 7.3.5*, the book's $C_0^2(\mathbb R^n)$ is read as $C_0^2(\mathbb R^2)$, since $f$ is a function of $(t,x)$. This is a slip in the book (row 6 of the misprint list). The derivatives are those of $t\mapsto f(t,x_0)$ and of $x\mapsto f(t_0,x)$.
- 1 is not stated in the book. It says that $Af(x)$ is well defined.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.Generator`

**Lean:** `AnalysisBase.Stochastic.HasGeneratorAt.unique`, in `AnalysisBase.Stochastic.Generator`

```lean
AnalysisBase.Stochastic.HasGeneratorAt.unique.{u_1, u_2} {Ω : Type u_1} {E : Type u_2}
  {mΩ : MeasurableSpace Ω} {X : NNReal → Ω → E} {P : MeasureTheory.Measure Ω} {f : E → ℝ} {x : E}
  {a a' : ℝ} (h : AnalysisBase.Stochastic.HasGeneratorAt X P f x a)
  (h' : AnalysisBase.Stochastic.HasGeneratorAt X P f x a') : a = a'
```

**Proof record:** [[Ito-Diffusion-Generator-Formula.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion-Multidim]]
- [[Ito-Class]]
- [[Ito-Diffusion]]
- [[Ito-Diffusion-Generator]]
- [[Ito-Process-Multidim]]
<!-- generated:end -->
