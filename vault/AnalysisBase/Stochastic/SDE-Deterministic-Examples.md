---
type: "theorem"
title: "Why the conditions of the existence and uniqueness theorem are needed"
summary: "dX/dt = X², X_0 = 1, whose b(x) = x² has no linear growth, has the unique solution 1/(1 - t), which explodes at t = 1, so no global solution; dX/dt = 3X^{2/3}, X_0 = 0, whose b is not Lipschitz at 0, has the solutions 0 for t ≤ a and (t - a)³ for t > a, one for each a > 0 (Øksendal, Remarks after Theorem 5.2.1)."
tags: ["analysis", "stochastic", "stochastic-differential-equation", "ode", "oksendal"]
aliases: ["Oksendal (5.2.6)", "Oksendal (5.2.7)", "explosion of dX/dt = X^2", "non-uniqueness of dX/dt = 3X^(2/3)"]
lean: ["AnalysisBase.Stochastic.not_exists_abs_sq_le_mul_one_add_abs", "AnalysisBase.Stochastic.hasDerivAt_one_div_one_sub", "AnalysisBase.Stochastic.lt_one_and_eq_one_div_one_sub", "AnalysisBase.Stochastic.not_exists_abs_rpow_two_thirds_sub_le", "AnalysisBase.Stochastic.hasDerivAt_ite_sub_pow_three", "AnalysisBase.Stochastic.injOn_ite_sub_pow_three"]
challenge: "Challenges.AnalysisBase.Stochastic.SDEDeterministicExamples"
task: "OKSENDAL-SDE-DETERMINISTIC-EXAMPLES"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Two deterministic equations ($\sigma=0$) show that the growth condition (5.2.1) and the Lipschitz condition (5.2.2) of [[SDE-Existence-Uniqueness]] are natural.

**Explosion** (5.2.6). Consider $\frac{dX_t}{dt}=X_t^2$, $X_0=1$.

1. $b(x)=x^2$ does not satisfy (5.2.1): there is no $C$ with $|x^2|\le C(1+|x|)$ for all $x\in\mathbb R$.
2. $X_t=\frac1{1-t}$ solves it for $t<1$: it is $1$ at $t=0$, and its derivative at each $t<1$ is $X_t^2$.
3. It is the only solution, and there is no global one. Let $T\in\mathbb R$, and let $X$ be continuous on $[0,T]$, with $X_0=1$ and right derivative $X_t^2$ at each $t\in[0,T)$. Then $T<1$, and $X_t=\frac1{1-t}$ for $t\in[0,T]$.

**Non-uniqueness** (5.2.7). Consider $\frac{dX_t}{dt}=3X_t^{2/3}$, $X_0=0$, where $x^{2/3}=|x|^{2/3}$ is the square of the real cube root.

4. $b(x)=3|x|^{2/3}$ does not satisfy (5.2.2) at $x=0$: there is no $D$ with $|b(x)-b(0)|\le D|x-0|$ for all $x\in\mathbb R$.
5. For each $a>0$, the function $X^a_t=0$ for $t\le a$ and $X^a_t=(t-a)^3$ for $t>a$ solves it. It is $0$ at $t=0$, and its derivative at every $t\in\mathbb R$ is $3|X^a_t|^{2/3}$.
6. The solutions $X^a$, $a>0$, are pairwise different functions.

## Why it matters

The two examples show what fails without the hypotheses of Theorem 5.2.1. Without linear growth, a solution can explode in finite time. Without the Lipschitz condition, uniqueness fails.

## Proof idea

1. For large $|x|$, $x^2>C(1+|x|)$. The derivative of $(1-t)^{-1}$ is $(1-t)^{-2}$. Let $X$ be a solution on $[0,T]$. Its right derivative $X_t^2$ is nonnegative, so $X_t\ge X_0=1$ on $[0,T]$. Then $\frac1{X_t}+t$ has right derivative $-\frac{X_t^2}{X_t^2}+1=0$ on $[0,T)$ and is continuous on $[0,T]$, so it is constant, equal to its value $1$ at $0$. Hence $1-t=\frac1{X_t}>0$ for every $t\in[0,T]$, which gives $T<1$ and $X_t=\frac1{1-t}$. (If $T<0$ the interval is empty and both claims hold trivially.)
2. For small $x>0$, $3x^{2/3}>Dx$, since $x^{1/3}\to0$. Off $t=a$, $X^a$ is locally $0$ or $(t-a)^3$, with derivative $0$ or $3(t-a)^2=3((t-a)^3)^{2/3}$. At $t=a$, $|X^a_s|\le|s-a|^3$ gives derivative $0=3|X^a_a|^{2/3}$. For $0<a<a'$, $X^a_{a'}=(a'-a)^3\ne0=X^{a'}_{a'}$.

## Fidelity

Øksendal (6th edition), Remarks after Theorem 5.2.1, printed pp. 70–71, motivates conditions (5.2.1) and (5.2.2) by two equations with $\sigma=0$. a) $\frac{dX_t}{dt}=X_t^2$, $X_0=1$ (5.2.6), where $b(x)=x^2$ violates (5.2.1): its only solution is $X_t=\frac1{1-t}$, $0\le t<1$, so no solution exists for all $t$. b) $\frac{dX_t}{dt}=3X_t^{2/3}$, $X_0=0$ (5.2.7), where $b(x)=3x^{2/3}$ isn't Lipschitz at $x=0$, so (5.2.2) fails: for each $a>0$ there is the solution equal to $0$ up to time $a$ and to $(t-a)^3$ afterwards, so uniqueness fails. Differences, all deliberate:

- *Solutions.* A solution of (5.2.6) on $[0,T]$ is a function continuous on $[0,T]$ with right derivative $X_t^2$ at each $t\in[0,T)$. This is the weakest usual reading of the equation there: a differentiable solution is one, and so is a continuous solution of the integral equation (5.2.3) with $\sigma=0$, by the fundamental theorem of calculus. "Unique" and "impossible to find a global solution" become one statement: every solution on $[0,T]$ is $\frac1{1-t}$, and none exists once $T\ge1$.
- The explicit solutions are stated with their derivatives at every $t<1$, and at every real $t$, which is stronger than on $[0,1)$ and $[0,\infty)$.
- *$x^{2/3}$.* For negative $x$ the book's $x^{2/3}$ is read as $|x|^{2/3}$, the square of the real cube root, since Lean's real power of a negative number is not that. The solutions are nonnegative, so this matters only for the Lipschitz statement, which is about $x$ near $0$ and fails already for $x>0$.
- "Does not satisfy (5.2.2) at $x=0$" is read as: no Lipschitz bound holds between $0$ and the other points. This is stronger than the failure of (5.2.2) itself.
- "More than one solution" is read as: the solutions $X^a$, $a>0$, are pairwise different.
- The remark that (5.2.1) prevents explosion in general, and the meaning of uniqueness (5.2.8), are [[SDE-Existence-Uniqueness]].

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.SDEDeterministicExamples`

**Lean:** `AnalysisBase.Stochastic.not_exists_abs_sq_le_mul_one_add_abs`, in `AnalysisBase.Stochastic.SDEDeterministicExamples`

```lean
AnalysisBase.Stochastic.not_exists_abs_sq_le_mul_one_add_abs :
  ¬∃ C, ∀ (x : ℝ), |x ^ 2| ≤ C * (1 + |x|)
```

**Proof record:** [[SDE-Deterministic-Examples.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
