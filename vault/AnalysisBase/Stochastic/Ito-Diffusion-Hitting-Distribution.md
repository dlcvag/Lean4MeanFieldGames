---
type: "theorem"
title: "First exit times and the mean value property for Itô diffusions"
summary: "The first exit time τ_H from a Borel set H of an adapted process with continuous paths is a stopping time when the filtration is right-continuous and contains the null sets. If X is an Itô diffusion with Lipschitz coefficients started at x ∈ G, G and H are Borel sets, the closure of G is in H and τ_H is finite almost surely, then E^x[f(X_{τ_H})] is the integral over the boundary of G of E^y[f(X_{τ_H})] against the law of X_{τ_G}, the harmonic measure of X on the boundary of G (Øksendal, Example 7.2.2 and (7.2.6) to (7.2.9))."
tags: ["analysis", "stochastic", "stochastic-differential-equation", "diffusion", "stopping-time", "harmonic-measure", "oksendal"]
aliases: ["Oksendal Example 7.2.2", "Oksendal (7.2.6)", "Oksendal (7.2.7)", "Oksendal (7.2.8)", "Oksendal (7.2.9)", "mean value property for diffusions", "hitting distribution", "harmonic measure of a diffusion"]
lean: ["AnalysisBase.Stochastic.isStoppingTime_firstExitTime_of_isOpen", "AnalysisBase.Stochastic.isStoppingTime_firstExitTime", "AnalysisBase.Stochastic.indicator_firstExitTime_shift", "AnalysisBase.Stochastic.firstExitTime_eq_of_closure_subset", "AnalysisBase.Stochastic.mem_frontier_of_firstExitTime_eq", "AnalysisBase.Stochastic.aemeasurable_firstExitTime", "AnalysisBase.Stochastic.aemeasurable_comp_firstExitTime", "AnalysisBase.Stochastic.ae_firstExitTime_ne_top_of_isItoDiffusion", "AnalysisBase.Stochastic.integral_comp_firstExitTime_eq_integral_frontier"]
challenge: "Challenges.AnalysisBase.Stochastic.HittingDistribution"
task: "OKSENDAL-ITO-DIFFUSION-HITTING-DISTRIBUTION"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

For a set $H$, $a\ge0$ and a path $w$, let $\tau_H^a(w)=\inf\{t>a;w_t\notin H\}\in[0,\infty]$ be the first exit time from $H$ after $a$ ([[First-Exit-Time]]), and $\tau_H=\tau_H^0$. For a process, these are taken at each of its paths.

**Paths.** Let $E$ be a topological space, $w:[0,\infty)\to E$ a path and $G,H\subseteq E$.

1. For $g:E\to\mathbb R$ let $\eta(v)=g(v_{\tau_H(v)})$ if $\tau_H(v)\lt\infty$, and $\eta(v)=0$ otherwise. The path of $w$ after the time $a$ is $v_r=w_{a+r}$, $r\ge0$, and for it
$$\eta(v)=g(w_{\tau_H^a(w)})\ \text{ if }\tau_H^a(w)\lt\infty,\qquad\eta(v)=0\ \text{ otherwise.}\qquad(7.2.6)$$
2. If $w$ is continuous, $\overline G\subseteq H$ and $a=\tau_G(w)\lt\infty$, then $\tau_H^a(w)=\tau_H(w)$. $\ (7.2.7)$
3. If $w$ is continuous, $w_0\in G$ and $a=\tau_G(w)\lt\infty$, then $w_a\in\partial G$.

**Stopping times and random variables.** Let $E$ be a Polish space with its Borel sets, and $X$ a process with values in $E$.

4. (Example 7.2.2, open sets.) Let $X$ be adapted to a filtration $(\mathcal F_t)$, let all its paths be continuous, and let $U\subseteq E$ be open with $X_0(\omega)\in U$ for every $\omega$. Then $\tau_U$ is a stopping time for $(\mathcal F_t)$.
5. (Example 7.2.2, Borel sets.) Let $X$ be adapted to a filtration $(\mathcal F_t)$ that is right-continuous and contains every set of measure $0$ for a finite measure $P$, and let almost every path of $X$ be continuous. Then $\tau_H$ is a stopping time for $(\mathcal F_t)$, for every Borel set $H\subseteq E$.
6. Let $P$ be a finite measure, let each $X_t$ be measurable and almost every path of $X$ continuous. Then, for every Borel set $H\subseteq E$ and $a\ge0$, $\tau_H^a$ agrees with a random variable outside a set of measure $0$.
7. So does $X_{\tau_H^a}$.

**The mean value property.** Let $X$ be the Itô diffusion
$$dX_t=b(X_t)\,dt+\sigma(X_t)\,dB_t,\qquad t\ge0,\qquad X_0=x,$$
in $\mathbb R^n$ on $(\Omega,P)$ ([[Ito-Diffusion]]), and for each $y\in\mathbb R^n$ let $Y^y$ be an Itô diffusion with the same coefficients and $Y^y_0=y$, all on one probability space $(\Omega',P')$ and for one Brownian motion. Let $G,H\subseteq\mathbb R^n$ be Borel sets with $\overline G\subseteq H$, and suppose that $\tau_H\lt\infty$ almost surely for $X$. The **harmonic measure** of $X$ on $\partial G$ is the law of $X_{\tau_G}$,
$$\mu_G^x(F)=P(X_{\tau_G}\in F).$$

8. For $\mu_G^x$-almost every $y$, also $\tau_H\lt\infty$ almost surely for $Y^y$.
9. Let $x\in G$, let $f:\mathbb R^n\to\mathbb R$ be a bounded Borel function and $\phi(y)=E'[f(Y^y_{\tau_H})]$. Then
$$E[f(X_{\tau_H})]=\int_{\partial G}\phi(y)\,d\mu_G^x(y).\qquad(7.2.8),\ (7.2.9)$$

## Why it matters

To leave $H$, the diffusion must first leave $G$, and then it starts afresh from the point of $\partial G$ where it left. So the expected value of $f$ at the exit from $H$, seen from $x$, is the average over $\partial G$ of the same expected values, seen from the points of $\partial G$. For Brownian motion and a ball $G$ this is the mean value property of harmonic functions. The book uses it to solve the generalized Dirichlet problem in Chapter 9.

## Proof idea

The book proves (7.2.6) by approximating $\eta$, reads (7.2.7) from it, and puts both in the strong Markov property (7.2.5). The proof here has the same steps. The work is in measurability, since $\tau_H$ depends on a path at uncountably many times.

1. *Paths.* A time $t=a+r$ with $r>0$ has $w_t\notin H$ exactly when $v_r\notin H$, so $\tau_H^a(w)=a+\tau_H(v)$, which is 1. Before $\tau_G$ a path is in $G$, and at $\tau_G$ it is in $\overline G$ by continuity. So it is in $H$ at all times in $(0,\tau_G]$ if $\overline G\subseteq H$, which is 2. It can't be in the interior of $G$ at $\tau_G$, since then it would stay in $G$ for a while, which is 3.
2. *Open sets.* If $X_0\in U$, then $\tau_U$ is the time when $X$ first reaches the closed set $E\setminus U$, and this is attained. So $\{\tau_U\le t\}$ says that the path is in $E\setminus U$ at some time in $[0,t]$, which the values of $X$ at countably many times in $[0,t]$ decide.
3. *Borel sets.* A continuous path is determined by its values at the dyadic times, a point $q$ of the Polish space $E^{\mathbb N\times\mathbb N}$, by one Borel function $(q,t)\mapsto R_t(q)$. Now $\{q:\tau_H^a(R(q))\lt t\}$ is the projection of the Borel set $\{(q,s):a\lt s\lt t,\ R_s(q)\notin H\}$. So it is analytic, and by Lusin's theorem it is measurable up to a null set, for every finite measure. This gives 6 and 7. With the path stopped at $t$ it gives that $\{\tau_H^a\lt t\}$ agrees with an event of $\mathcal F_t$ up to a null set, and so 5.
4. *The mean value property.* By 3, $\tau_G$ is a stopping time up to null sets, and the strong Markov property for laws ([[Ito-Diffusion-Strong-Markov-Property]]) holds for such times: the law of the path of $X$ after $\tau_G$ is the mixture of the laws of the $Y^y$, with $y$ distributed as $X_{\tau_G}$. For this law, $\eta$ of 1 agrees with a bounded measurable function of the path up to a null set, and the null set is a null set for the law of $Y^y$ for almost every $y$. So $E[\eta(X_{\tau_G+\cdot})]=\int E'[\eta(Y^y)]\,d\mu_G^x(y)$. By 1 and 2 of the statement the left side is $E[f(X_{\tau_H})]$, and by 3 of the statement $\mu_G^x$ lives on $\partial G$, which is 9. In the same way, $\tau_H$ is finite at almost every path for the law of the path after $\tau_G$, so for almost every $y$ it is finite almost surely for $Y^y$, which is 8.

## Fidelity

Øksendal (6th edition), Example 7.2.2, printed p. 119. For an open $U\subset\mathbb R^n$, the first exit time $\tau_U:=\inf\{t>0;X_t\notin U\}$ is a stopping time for $\{\mathcal M_t\}$; the reason given is the identity $\{\omega;\tau_U\le t\}=\bigcap_m\bigcup_{r\in\mathbb Q,r\lt t}\{\omega;X_r\notin K_m\}\in\mathcal M_t$, where the $K_m$ are closed and increase to $U=\bigcup_mK_m$. For an arbitrary $H\subset\mathbb R^n$ the book sets $\tau_H=\inf\{t>0;X_t\notin H\}$. It adds the null sets to $\mathcal M_t$, which makes the family right-continuous, $\mathcal M_t=\mathcal M_{t+}=\bigcap_{s>t}\mathcal M_s$ (it cites Chung (1982), Theorem 2.3.4, p. 61), and then $\tau_H$ is a stopping time for every Borel $H$ (it cites Dynkin (1965 II), 4.5.C.e, p. 111).

Page 122: $H\subset\mathbb R^n$ is measurable, $\tau_H$ is the exit time from $H$ of an Itô diffusion $X_t$, $\alpha$ is a second stopping time, and $g$ is bounded and continuous on $\mathbb R^n$. With $\eta=g(X_{\tau_H})\mathcal X_{\{\tau_H\lt\infty\}}$ and $\tau_H^\alpha=\inf\{t>\alpha;X_t\notin H\}$, the book obtains $\theta_\alpha\eta\cdot\mathcal X_{\{\alpha\lt\infty\}}=g(X_{\tau_H^\alpha})\mathcal X_{\{\tau_H^\alpha\lt\infty\}}$ (7.2.6). Page 123 takes $\alpha=\tau_G$ for a measurable $G\subset\subset H$, with $\tau_H\lt\infty$ a.s. $Q^x$. Then $\tau_H^\alpha=\tau_H$, so $\theta_{\tau_G}g(X_{\tau_H})=g(X_{\tau_H})$ (7.2.7), and with (7.2.5), for $f$ bounded and measurable and $x\in G$, $E^x[f(X_{\tau_H})]=E^x[E^{X_{\tau_G}}[f(X_{\tau_H})]]=\int_{\partial G}E^y[f(X_{\tau_H})]\cdot Q^x[X_{\tau_G}\in dy]$ (7.2.8). The harmonic measure of $X$ on $\partial G$ is $\mu_G^x(F)=Q^x[X_{\tau_G}\in F]$ for $F\subset\partial G$ and $x\in G$, and (7.2.8) becomes the mean value property of $\phi(x)=E^x[f(X_{\tau_H})]$: $\phi(x)=\int_{\partial G}\phi(y)d\mu_G^x(y)$ for all $x\in G$ (7.2.9), for every Borel $G\subset\subset H$. Differences, all deliberate and to be confirmed by the owner:

- *(7.2.6) and (7.2.7) are stated for each path*, with $\eta$ a function of the path, as in (7.2.5). At an $\omega$ with $\alpha(\omega)=a\lt\infty$, 1 is (7.2.6), for $g$ with no condition. Only the value of $\alpha$ at $\omega$ enters.
- *$G\subset\subset H$* is read as $\overline G\subseteq H$. The book's notation usually asks also that $\overline G$ be compact, which is not needed.
- *$E^y[f(X_{\tau_H})]$* is written out as $E'[f(Y^y_{\tau_H})]$ for any family of diffusions $Y^y$ started at the points $y$, as in [[Ito-Diffusion-Markov-Property]]. Such a family exists by [[Ito-Diffusion-Homogeneity]].
- *Finiteness from the points of $\partial G$.* The book assumes $\tau_H\lt\infty$ almost surely from $x$, and uses $E^y[f(X_{\tau_H})]$ for $y\in\partial G$. From some of these $y$ the diffusion may stay in $H$ forever with positive probability. By 8 they are a null set for $\mu_G^x$, so (7.2.9) doesn't depend on what $f(Y^y_{\tau_H})$ is where $\tau_H=\infty$. In Lean it is $f$ at an arbitrary time of the path.
- *The harmonic measure* is defined in the Lean statements by its formula, as the image of $P$ under $X_{\tau_G}$, and is a measure on $\mathbb R^n$. By 3 it lives on $\partial G$ when $x\in G$. By 7 the image is the law of a random variable.
- *The filtration of the diffusion* need not be right-continuous or contain the null sets in 8 and 9. So $\tau_G$ need not be a stopping time there, and $\tau_H$ need not be a random variable: they are up to null sets, which is enough.
- *Example 7.2.2 for open sets* (4). The identity printed in the book is false for some paths and some $K_m$ (row 5 of the misprint list). The statement is for processes whose paths are all continuous and all start in $U$, and then it needs no null sets. For other processes $\{\tau_U=0\}$ need not be in $\mathcal M_0$, and 5 applies.
- *Example 7.2.2 for Borel sets* (5). The right-continuity of $\mathcal M_t$ after adding the null sets, which the book cites from Chung, is an assumption on the filtration here. It is not formalized that the filtrations of the book have it.
- 1 to 7 are for paths in any topological space or in any Polish space, not only in $\mathbb R^n$.
- 3, 6, 7 and 8 are not stated in the book, which uses them.

<!-- generated:start -->
## Formal status

**Label:** Proved (wording under review)
**Evidence:** proof checked. **Origin:** local. **Review:** pending.

**Challenge:** `Challenges.AnalysisBase.Stochastic.HittingDistribution`

**Lean:** `AnalysisBase.Stochastic.isStoppingTime_firstExitTime_of_isOpen`, in `AnalysisBase.Stochastic.FirstExitTimePath`

```lean
AnalysisBase.Stochastic.isStoppingTime_firstExitTime_of_isOpen.{u_1, u_2} {Ω : Type u_1}
  {E : Type u_2} {mΩ : MeasurableSpace Ω} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E]
  [BorelSpace E] {ℱ : MeasureTheory.Filtration NNReal mΩ} {X : NNReal → Ω → E}
  (hX : MeasureTheory.Adapted ℱ X) (hXc : ∀ (ω : Ω), Continuous fun t => X t ω) {U : Set E}
  (hU : IsOpen U) (hX0 : ∀ (ω : Ω), X 0 ω ∈ U) :
  MeasureTheory.IsStoppingTime ℱ fun ω => AnalysisBase.Stochastic.firstExitTime U 0 fun t => X t ω
```

**Proof record:** [[Ito-Diffusion-Hitting-Distribution.proof]]

## Lean dependencies

- [[First-Exit-Time]]
- [[Ito-Diffusion]]
<!-- generated:end -->
