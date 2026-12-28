---
type: "theorem"
title: "The characteristic operator of an Itô diffusion on C² functions"
summary: "If X is the Itô diffusion dX = b(X) dt + σ(X) dB with Lipschitz coefficients and f is C², then the characteristic operator of X is defined for f, and 𝒜 f = ∑ b_i ∂_i f + ½ ∑ (σ σᵀ)_{ij} ∂_ij f. A point x where b and σ vanish is a trap, and if x is not a trap then the first exit time from some open set around x has a finite expectation (Øksendal, Lemma 7.5.3 and Theorem 7.5.4)."
tags: ["analysis", "stochastic", "stochastic-differential-equation", "diffusion", "characteristic-operator", "generator", "first-exit-time", "oksendal"]
aliases: ["Oksendal Lemma 7.5.3", "Oksendal Theorem 7.5.4", "Oksendal (7.5.2)", "expected exit time from a small set"]
lean: ["AnalysisBase.Stochastic.HasCharacteristicOperatorAt.unique", "AnalysisBase.Stochastic.isTrap_iff_ae_firstExitTime_singleton_eq_top", "AnalysisBase.Stochastic.isTrap_of_isItoDiffusion", "AnalysisBase.Stochastic.exists_lintegral_firstExitTime_lt_top_of_not_isTrap", "AnalysisBase.Stochastic.hasCharacteristicOperatorAt_of_isItoDiffusion"]
challenge: "Challenges.AnalysisBase.Stochastic.CharacteristicOperator"
task: "OKSENDAL-ITO-DIFFUSION-CHARACTERISTIC-OPERATOR-FORMULA"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

The characteristic operator $\mathcal A$ and traps are those of [[Ito-Diffusion-Characteristic-Operator]], and $\tau_U$ is the first exit time from $U$.

1. (Definition 7.5.1.) There is at most one $a$ with $\mathcal Af(x)=a$.
2. (After Definition 7.5.2.) Let $X$ be a process with $X_0=x$ almost surely. Then $x$ is a trap for $X$ if and only if $\tau_{\{x\}}=\infty$ almost surely.

Let $X$ be the Itô diffusion $dX_t=b(X_t)\,dt+\sigma(X_t)\,dB_t$ in $\mathbb R^n$ started at $x$ ([[Ito-Diffusion]]).

3. If $b(x)=0$ and $\sigma(x)=0$, then $x$ is a trap for $X$.
4. **Lemma 7.5.3.** If $x$ is not a trap for $X$, then there is an open set $U\ni x$ with $E[\tau_U]\lt\infty$.
5. **Theorem 7.5.4.** Let $f\in C^2(\mathbb R^n)$. Then $\mathcal Af(x)$ is defined, and
$$\mathcal Af(x)=\sum_ib_i(x)\frac{\partial f}{\partial x_i}(x)+\frac12\sum_{i,j}(\sigma\sigma^T)_{ij}(x)\frac{\partial^2f}{\partial x_i\partial x_j}(x).\qquad(7.5.2)$$

The first exit time $\tau_U$ is that of [[First-Exit-Time]]. The right side of (7.5.2) is the operator $L$ of [[Ito-Diffusion-Generator]].

## Why it matters

Theorem 7.3.3 gives the generator only on $C^2$ functions with compact support. The characteristic operator is $L$ on all of $C^2(\mathbb R^n)$, which is what the solutions of boundary value problems need (Chapter 9). With the strong Markov property and the continuity of the paths, it makes an Itô diffusion a diffusion in Dynkin's sense.

## Proof idea

1. *Traps.* If $b(x)=0$ and $\sigma(x)=0$, the constant process $x$ solves the equation, and solutions are unique ([[Ito-Diffusion-Homogeneity]]).
2. *Finite expected exit times.* Let $g$ be $C^2$ with $Lg(x)\ne0$. Let $c=|Lg(x)|/2$, and let $U$ be a ball around $x$ with $|Lg-Lg(x)|\le c$ on its closure. For $\sigma_k=\min(k,\tau_U)$, Dynkin's formula ([[Dynkin-Formula]]) gives
$$E[g(X_{\sigma_k})]-g(x)=E\Big[\int_0^{\sigma_k}Lg(X_s)\,ds\Big],$$
whose absolute value is at least $c\,E[\sigma_k]$. So $c\,E[\sigma_k]\le2\sup_U|g|$ for every $k$, and $E[\tau_U]\lt\infty$ by monotone convergence.
3. *Lemma 7.5.3*, for which the book refers to Dynkin. Suppose that $E[\tau_U]=\infty$ for every open $U\ni x$. By 2, $Lg(x)=0$ for every $g\in C^2$. With $g(y)=y_i$ this is $b_i(x)=0$. With $g(y)=(y_i-x_i)^2$ it is $\sum_l\sigma_{il}(x)^2=0$. So $x$ is a trap by 1.
4. *Theorem 7.5.4.* If $E[\tau_U]=\infty$ for every open $U\ni x$, then $\mathcal Af(x)=0$ by definition, and $Lf(x)=0$ by 2. Otherwise $E[\tau_U]\lt\infty$ for all small $U$. Such a $U$ is bounded, so Dynkin's formula holds at $\tau_U$ for every $f\in C^2$ (Remark (i)), and
$$\Big|\frac{E[f(X_{\tau_U})]-f(x)}{E[\tau_U]}-Lf(x)\Big|=\frac{\big|E\big[\int_0^{\tau_U}(Lf(X_s)-Lf(x))\,ds\big]\big|}{E[\tau_U]}\le\sup_{y\in\overline U}|Lf(y)-Lf(x)|,$$
which tends to $0$ as $U\downarrow x$, since $Lf$ is continuous.

## Fidelity

Øksendal (6th edition), p. 129, after Definition 7.5.2: $x$ is a trap exactly when $\tau_{\{x\}}=\infty$ a.s. $Q^x$; by strong uniqueness, any $x_0$ with $b(x_0)=\sigma(x_0)=0$ is one. Lemma 7.5.3, p. 129: a point $x$ that is not a trap has an open neighbourhood $U$ with $E^x[\tau_U]\lt\infty$. For the proof the book cites Dynkin (1965 I), Lemma 5.5, p. 139. Theorem 7.5.4, p. 129: "Let $f\in C^2$. Then $f\in\mathcal D_{\mathcal A}$ and $\mathcal Af=\sum_ib_i\frac{\partial f}{\partial x_i}+\frac12\sum_{i,j}(\sigma\sigma^T)_{ij}\frac{\partial^2f}{\partial x_i\partial x_j}$. (7.5.2)" Differences, all deliberate and to be confirmed by the owner:

- *The limit* $U\downarrow x$ is the one of [[Ito-Diffusion-Characteristic-Operator]], over open sets that shrink to $x$. With the book's words, decreasing sets with intersection $\{x\}$, Theorem 7.5.4 is false (row 7 of the misprint list).
- The theorem is for one diffusion $X$ started at one point $x$. As $x$ is any point, $f\in\mathcal D_{\mathcal A}$.
- *In the proof of the theorem* the book treats a trap with the generator of a function with compact support. Here the case is $E[\tau_U]=\infty$ for every $U$, which is the one in the definition, and traps are not needed.
- *The filtration* is any one for which $B$ is a Brownian motion and $X$ is adapted.
- 1 is not stated in the book. It says that $\mathcal Af(x)$ is well defined.
- The book also states that $\mathcal D_A\subseteq\mathcal D_{\mathcal A}$ always, with $\mathcal Af=Af$ on $\mathcal D_A$, and refers to Dynkin. This is not formalized.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.CharacteristicOperator`

**Lean:** `AnalysisBase.Stochastic.HasCharacteristicOperatorAt.unique`, in `AnalysisBase.Stochastic.CharacteristicOperator`

```lean
AnalysisBase.Stochastic.HasCharacteristicOperatorAt.unique.{u_1, u_2} {Ω : Type u_1} {E : Type u_2}
  {mΩ : MeasurableSpace Ω} [TopologicalSpace E] {X : NNReal → Ω → E} {P : MeasureTheory.Measure Ω}
  {f : E → ℝ} {x : E} {a a' : ℝ} (h : AnalysisBase.Stochastic.HasCharacteristicOperatorAt X P f x a)
  (h' : AnalysisBase.Stochastic.HasCharacteristicOperatorAt X P f x a') : a = a'
```

**Proof record:** [[Ito-Diffusion-Characteristic-Operator-Formula.proof]]

## Lean dependencies

- [[First-Exit-Time]]
- [[Ito-Diffusion]]
- [[Ito-Diffusion-Characteristic-Operator]]
- [[Ito-Diffusion-Generator]]
<!-- generated:end -->
