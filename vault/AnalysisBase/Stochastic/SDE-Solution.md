---
type: "definition"
title: "Solutions of stochastic differential equations"
summary: "X solves dX_t = b(t, X_t) dt + σ(t, X_t) dB_t on [0, T] with X_0 = Z, for an m-dimensional B and a filtration, when X is jointly measurable, adapted, has almost every path continuous on [0, T] and E ∫_0^T |X_t|² dt < ∞, the integrands b_i(s, X_s) and σ_ij(s, X_s) are those of an Itô process on [0, T], and X_i(t) = Z_i + ∫_0^t b_i(s, X_s) ds + Σ_j ∫_0^t σ_ij(s, X_s) dB_j almost surely for each t ≤ T and each i (Øksendal, Theorem 5.2.1, (5.2.3)–(5.2.5))."
tags: ["analysis", "stochastic", "stochastic-differential-equation", "oksendal"]
aliases: ["Oksendal (5.2.3)", "solution of an SDE", "strong solution of a stochastic differential equation"]
lean: ["AnalysisBase.Stochastic.IsSDESolution", "AnalysisBase.Stochastic.IsSDESolution.mk"]
task: ""
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, let $T\ge0$, let $B=(B_1,\dots,B_m)$ be a process with values in $\mathbb R^m$, let $Z:\Omega\to\mathbb R^n$, and let $b:[0,\infty)\times\mathbb R^n\to\mathbb R^n$ and $\sigma:[0,\infty)\times\mathbb R^n\to\mathbb R^{n\times m}$. A process $X:[0,\infty)\times\Omega\to\mathbb R^n$ **solves the stochastic differential equation**
$$dX_t=b(t,X_t)\,dt+\sigma(t,X_t)\,dB_t,\qquad0\le t\le T,\qquad X_0=Z\qquad(5.2.3)$$
if

1. $(t,\omega)\mapsto X_t(\omega)$ is jointly measurable;
2. $X$ is adapted to $(\mathcal F_t)$: each $X_t$ is $\mathcal F_t$-measurable (5.2.4);
3. almost every path $t\mapsto X_t(\omega)$ is continuous on $[0,T]$;
4. $E\int_0^T|X_t|^2\,dt<\infty$ (5.2.5);
5. the integrands are those of an Itô process on $[0,T]$: for each $i$, the process $(s,\omega)\mapsto b_i(s,X_s(\omega))$ is jointly measurable and adapted to $(\mathcal F_t)$, and $\int_0^T|b_i(s,X_s)|\,ds<\infty$ almost surely; and for each $i$ and $j$, the process $(s,\omega)\mapsto\sigma_{ij}(s,X_s(\omega))$ is in the class $\mathcal W(0,T)$ ([[Ito-Class-W]]);
6. for each $t\in[0,T]$ and each $i$, almost surely,
$$X_i(t)=Z_i+\int_0^tb_i(s,X_s)\,ds+\sum_{j=1}^m\int_0^t\sigma_{ij}(s,X_s)\,dB_j(s),$$
where the integrals against the coordinates $B_j$ are the integral (3.3.1) on $\mathcal W(0,t)$ ([[Ito-Integral-W]]).

At $t=0$ condition 6 gives $X_0=Z$ almost surely.

The definition is a relation between $X$, $b$, $\sigma$, $Z$, $B$, the filtration and $P$, and asks nothing of $B$ or of $P$. It is the book's notion of a solution when $P$ is a probability measure and $B$ is an $m$-dimensional Brownian motion for the filtration ([[Filtered-Brownian-Motion-Multidim]]), which the theorems about solutions assume. For other $B$ or $P$ the stochastic integrals of condition 6 may be the junk value of [[Ito-Integral-W]], and the relation has no such meaning.

The measurability and adaptedness in condition 5, like conditions 1 and 2, are asked at all times $s\ge0$, so they also involve $b$, $\sigma$ and $X$ after $T$. The integrability in condition 5, the membership in $\mathcal W(0,T)$ apart from its measurability and adaptedness, and conditions 3, 4 and 6 involve only times in $[0,T]$.

The integrals in $ds$ over $[0,t]$ and in $dt$ over $[0,T]$ are taken with Lebesgue measure on the interval as a measure on the time axis, as in [[Ito-Class]].

## Why it matters

These are the solutions whose existence and uniqueness Øksendal proves under a Lipschitz condition and a linear growth condition ([[SDE-Existence-Uniqueness]]), the strong solutions of Section 5.3. Condition 5 says that the integrands of condition 6 are admissible: the drift integral is a Lebesgue integral of an integrable function, and the stochastic integral is the integral (3.3.1) of a process of $\mathcal W(0,t)$, for every $t\le T$. When $B$ is a Brownian motion for the filtration, that integral is then determined up to a null set ([[Ito-Integral-W-Uniqueness]]). Without it the equation could hold by accident: for $b(t,x)=1/t$ and $\sigma=0$ the integral $\int_0^t ds/s$ diverges, its value in Lean is $0$, and $X=0$ would satisfy condition 6. For measurable $b$ and $\sigma$ with the growth condition (5.2.1) of that theorem, conditions 1, 2 and 4 imply condition 5. With condition 5, a solution is on $[0,T]$ an Itô process in the sense of [[Ito-Process-Multidim]], with drift $b_i(s,X_s)$ and diffusion $\sigma_{ij}(s,X_s)$.

## Behaviour

In Lean it is `IsSDESolution X b σ Z B ℱ P T : Prop`, for `X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)`, `b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`, the diffusion coefficient `σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ`, written `σ t x i j`, `Z : Ω → EuclideanSpace ℝ (Fin n)` and `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)`. It is a structure with the fields `measurable`, `adapted`, `ae_continuousOn` and `lintegral_sq_lt_top` for conditions 1–4, the fields `measurable_drift`, `adapted_drift`, `ae_lintegral_drift_lt_top` and `mem_itoClassW` for condition 5, and `ae_eq` for condition 6. Condition 4 is the lower Lebesgue integral `∫⁻ ω, ∫⁻ t, ‖X t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞`. The integral of condition 5 is the lower Lebesgue integral `∫⁻ s, ‖b s (X s ω) i‖ₑ ∂(timeVolume 0 T) < ∞`, for almost every `ω`, and the last part is `(fun s ω ↦ σ s (X s ω) i j) ∈ itoClassW ℱ P 0 T`. Condition 6 has the form of (4.2.1) in [[Ito-Process-Multidim]], with $X_0$ replaced by $Z$, drift $b_i(s,X_s)$ and diffusion $\sigma_{ij}(s,X_s)$. The theorems assume that $B$ is an $m$-dimensional Brownian motion for the filtration ([[Filtered-Brownian-Motion-Multidim]]).

## Fidelity

Øksendal (6th edition), Theorem 5.2.1, printed p. 70: the equation $dX_t=b(t,X_t)dt+\sigma(t,X_t)dB_t$, $0\le t\le T$, $X_0=Z$ (5.2.3), has one and only one $t$-continuous solution $X_t(\omega)$ that is adapted to the filtration $\mathcal F_t^Z$ generated by $Z$ and the $B_s(\cdot)$ with $s\le t$ (5.2.4) and satisfies $E\bigl[\int_0^T|X_t|^2dt\bigr]<\infty$ (5.2.5). The book names no separate class of solutions; it reads (5.2.3) through its integrated form (5.2.15), $X_t=X_0+\int_0^tb(s,X_s)ds+\int_0^t\sigma(s,X_s)dB_s$, "for all $t\in[0,T]$ … a.s.". This definition collects the properties of that sentence. Differences, all deliberate; the owner ruled on the third and the fourth on 19 December 2026 (`docs/SPEC_CHANGES.md`), and the others are still to be confirmed:

- The filtration $(\mathcal F_t)$ is a parameter in the role of the book's $\mathcal F_t^Z$, as $\mathcal H_t$ is for [[Ito-Process]]. The book's case, the filtration generated by $Z$ and the $B_s$, $s\le t$, is one instance, in the third statement of [[SDE-Existence-Uniqueness]].
- Joint measurability (condition 1) is not in the book, which gets it from its tacit convention that the integrals are $t$-continuous versions; it is asked as in [[Continuous-Ito-Process]] and in the hypotheses of [[Ito-Formula]], and the integrals of condition 6 need it.
- Condition 5 is not in the sentence of Theorem 5.2.1. The book presupposes it: it reads (5.2.3) as the Itô interpretation (5.1.2), p. 65, whose integrals are those of Chapters 3 and 4, so the drift must satisfy the conditions on $u$ of Definition 4.1.1 and the diffusion must be in $\mathcal W$ (Definition 3.3.2). The joint measurability of the drift is the owner's ruling ST3 (`docs/STOCHASTIC_PLAN.md`), as for [[Ito-Process]]. The conditions are asked on $[0,T]$, which gives them on $[0,t]$ for $t\le T$. A Codex audit of 19 December 2026 found that the definition without condition 5 admitted $X=0$ for $b(t,x)=1/t$, and the owner ruled that condition 5 be added.
- $t$-continuity is asked of almost every path, not every path, and on $[0,T]$, where the equation is posed. $X$ is defined for all $t\ge0$, and conditions 1 and 2 are asked for all $t$; a solution on $[0,T]$ extends past $T$, for instance by $X_{\min(t,T)}$, which keeps conditions 1–4 and 6. It keeps the measurability and adaptedness of condition 5 when $b$ and $\sigma$ are jointly measurable, as Theorem 5.2.1 assumes; for coefficients that are measurable only on $[0,T]\times\mathbb R^n$ it need not, and the coefficients have to be extended too, for instance by $b(\min(t,T),x)$. The owner ruled that conditions 1 and 2 stay asked for all $t$, since for measurable coefficients nothing is lost for existence or uniqueness.
- Condition 6 is the integrated form, almost surely for each $t$ and each coordinate $i$, as in [[Ito-Process-Multidim]], since the integral (3.3.1) is defined up to a null set for each interval. With almost surely continuous paths and versions of the integrals continuous in $t$ it would hold for all $t$ at once, almost surely, which is not proved here.
- $b$ and $\sigma$ are defined on $[0,\infty)\times\mathbb R^n$, not on $[0,T]\times\mathbb R^n$. Only their values for $t\le T$ enter the equation and the integrability conditions; the measurability and adaptedness of condition 5 are asked at all times, so they depend on the values after $T$ as well.
- $B$ is any process and $P$ any measure, where the book has a Brownian motion on a probability space; the Statement says what the definition means without them. The matrix $\sigma$ is the array `σ t x i j`, $1\le i\le n$, $1\le j\le m$, indexed from $0$. $\mathbb R^n$ and $\mathbb R^m$ are `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`.
- The name is this project's. No $n$-dimensional analogue of [[Continuous-Ito-Process]] is introduced: this structure carries its three properties itself.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Stochastic.IsSDESolution`, in `AnalysisBase.Spec.Stochastic.StochasticDifferentialEquation`

```lean
AnalysisBase.Stochastic.IsSDESolution.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  (X : NNReal → Ω → EuclideanSpace ℝ (Fin n))
  (b : NNReal → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (σ : NNReal → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ) (Z : Ω → EuclideanSpace ℝ (Fin n))
  (B : NNReal → Ω → EuclideanSpace ℝ (Fin m)) (ℱ : MeasureTheory.Filtration NNReal mΩ)
  (P : MeasureTheory.Measure Ω) (T : NNReal) : Prop
```

## Lean dependencies

- [[Ito-Class]]
- [[Ito-Class-W]]
- [[Ito-Integral-W]]
<!-- generated:end -->
