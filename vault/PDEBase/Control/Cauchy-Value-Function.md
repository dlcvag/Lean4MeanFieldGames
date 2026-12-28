---
type: "definition"
title: "Value function of the Cauchy problem"
summary: "The value u(x, t), the infimum over paths with integrable velocity ending at x at time t of the action, the integral of L along the path plus the initial cost at its starting point."
tags: ["pde", "control", "hamilton-jacobi"]
aliases: []
lean: ["PDEBase.Control.cauchyValue", "PDEBase.Control.cauchyAction", "PDEBase.Control.CauchyAdmissible", "PDEBase.Control.path", "PDEBase.Control.Euc"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ (a Lagrangian) and $u_0 : \mathbb{R}^n \to \mathbb{R}$ (an initial cost), and let $x \in \mathbb{R}^n$ and $t \in \mathbb{R}$.

For a velocity $\omega : \mathbb{R} \to \mathbb{R}^n$, the **path** of $\omega$ ending at $x$ at time $t$ ([[Velocity-Path]]) is $\gamma(r) = x + \int_t^r \omega(\sigma)\, d\sigma$, an oriented interval integral, so that $\gamma(t) = x$. Write $I_t = [\min(0, t), \max(0, t)]$ for the interval between $0$ and $t$, which is $[0, t]$ when $t \ge 0$. The velocity $\omega$ is **admissible** if $\omega$ is integrable on $I_t$ and $r \mapsto L(\gamma(r), \omega(r))$ is integrable on $I_t$. Its **action** is
$$
A(\omega) = \int_0^t L(\gamma(r), \omega(r))\, dr + u_0(\gamma(0)),
$$
with the oriented integral, which is $-\int_t^0$ when $t < 0$.
The **value function of the Cauchy problem** is
$$
u(x, t) = \inf \{ A(\omega) \,:\, \omega \text{ admissible} \},
$$
the infimum of a set of real numbers, with Lean's value $0$ when that set is not bounded below. The set is never empty: the velocity $\omega = 0$ is admissible. The book's value function is the case $t \ge 0$; the definition for $t < 0$ is a total extension that no result uses.

## Why it matters

This is the optimal-control formula for the solution of $u_t + H(x, Du) = 0$, $u(\cdot, 0) = u_0$, with $L$ the Legendre transform of $H$ ([[Lagrangian-Of-Hamiltonian]]). It satisfies the dynamic programming principle ([[Cauchy-Value-DPP]]) and the viscosity inequalities of the equation ([[Cauchy-Value-Viscosity-Solution]]).

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), Definition 2.22, label `eq:u optimal control Cauchy`, `chapter2-HJ.tex`, lines 750–754, with Remark 2.23 (lines 756–759) on absolutely continuous paths.
2. Differences from the book:
   - The book takes the infimum over paths $\gamma$ with $\gamma(t) = x$ and $\gamma' \in L^1([0, t])$. The definition takes it over velocities $\omega \in L^1([0, t])$ and the path they generate ending at $x$; these are exactly the absolutely continuous paths ending at $x$, since a path is absolutely continuous on $[0, t]$ if and only if it is the integral of an integrable function there. Remark 2.23 says that the book means absolutely continuous paths, which is the reading used here. Integrability of $\gamma'$ alone is weaker than absolute continuity: the Cantor function has derivative $0$ almost everywhere, which is integrable, and is not absolutely continuous. Read literally, with $\gamma'$ only an almost-everywhere derivative in $L^1$, the definition would admit such paths and change the value. For $n = 1$, $t = 1$, $x = 1$, $L(v) = v^2/2$ and $u_0(y) = \min(\lvert y \rvert, 1)$, the Cantor path from $0$ to $1$ has action $0$, while the value over absolutely continuous paths is $1/2$. This is misprint 33 of `paper_registry/misprints/Tran2021.md` and the finding `TRAN-DEF-2-22-AC`. Values of $\omega$ off $I_t$ are unused.
   - Admissibility also asks that $L$ be integrable along the path. Without it, a path whose action is $+\infty$ in the book would have Lean's integral $0$ and could lower the infimum. A path along which $L$ is not integrable has action $+\infty$ in the book when $L$ is bounded below, so excluding it doesn't change the book's infimum.
   - Junk values: when $L$ and $u_0$ are bounded below and $t \ge 0$ the set of actions is bounded below (`PDEBase.Control.cauchyValue_bddBelow`), so the infimum is genuine; every theorem about $u$ assumes these bounds or hypotheses that imply them. The book defines $u$ only for $t \ge 0$, where $I_t = [0, t]$ and the integral is the ordinary one. For $t < 0$ both integrability conditions are on $[t, 0]$, never on an empty interval, so no velocity with a non-integrable cost is admissible there either.
   - $\mathbb{R}^n$ is written with the abbreviation `Euc n` in the statement of `path`, which is the same type.
3. The definitions were moved unchanged on 10 December 2026: `CauchyAdmissible`, `cauchyAction` and `cauchyValue` from `PDEBase.Control.CauchyValue` to `PDEBase.Spec.Control.CauchyValue`, and `Euc` and `path` from `PDEBase.Control.ActionValueBasics` to `PDEBase.Spec.Control.Path` (`docs/SPEC_CHANGES.md`).
4. Misprints: misprint 33 of `paper_registry/misprints/Tran2021.md`, Remark 2.23's equivalence of an integrable derivative with absolute continuity (item 2 above); the statement uses the absolutely continuous reading.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.cauchyValue`, in `PDEBase.Spec.Control.CauchyValue`

```lean
PDEBase.Control.cauchyValue {n : ℕ} (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
  (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ
```

## Lean dependencies

- [[Velocity-Path]]
<!-- generated:end -->
