---
type: "definition"
title: "VI-solution"
summary: "A density and a BV value function satisfying the monotonicity-based variational inequality against every test pair."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.IsVISolution", "TimeDependentMFGChallenge.IsVISolution.mk"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $T,H,D_pH,m_0,u_T$ be as in [[GU-Problem-Setting]], with $m_0,u_T$ [[GU-Unit-Cube|fields]]; $m,u$ [[GU-Cylinder|space-time fields]]; $Du,\nu,u_0,u^{\rm tr}_T$ as in [[GU-BV-Function]]. The tuple $(m,u,Du,\nu,u_0,u^{\rm tr}_T)$ is a **VI-solution** if $m\in L^1(Q)$, $m\ge0$ a.e., $(u,Du,\nu,u_0,u^{\rm tr}_T)$ is a bounded-variation datum, and for every [[GU-VI-Test-Pair|test pair]] $(\mu,\upsilon)$ (with $\upsilon$ a [[GU-Test-Function|test function]]), with $F$ the integrand there:
- $F$ is almost everywhere strongly measurable on $Q$, and its negative part $\max(-F,0)$ is integrable on $Q$;
- if $F$ is integrable on $Q$ then
$$
0\le\int_Q F\,dz+\int\mu\,d\nu-\int_Q\mu\,\upsilon_t\,dz-\int_{[0,1)^d}m_0\bigl(\upsilon(0,\cdot)-u_0\bigr)dx+\int_{[0,1)^d}\mu(T,x)\bigl(u_T(x)-u^{\rm tr}_T(x)\bigr)dx,
$$
where $\int\mu\,d\nu$ is the [[GU-Signed-Integral|signed integral]].

## Why it matters

It is the solution concept built by [[GU-Theorem-Weak-Exists]], and the hypothesis of [[GU-Theorem-Weak-Is-Strong]].

## Fidelity

This is Definition 1.3 (`def.weak.sol`), `main.tex`, l. 328–339, with Problem 2 (l. 322–326) and Remark 1.4 (l. 341–346). Differences:

- **Extended integral.** The paper reads the first integral as an extended integral with values in $(-\infty,+\infty]$ ("all terms well-defined"). The Lean encodes this as: the integrand is measurable and its negative part is integrable; if it is integrable the inequality is required, and otherwise the integral is $+\infty$ and the inequality holds trivially. No `EReal`-valued integral exists in Mathlib. Measurability is required explicitly. Because the Lean integral of a non-integrable function is $0$, the conclusion is stated only under the integrability premise, so the inequality never holds by that convention.
- **The other four terms.** They are finite because of the bounded-variation datum, $m_0$, $\mu$ continuous and the traces in $L^1$. $\int\mu\,d\nu$ is over the open cylinder and includes the singular part of $u_t$.
- **Data and derivatives.** $Du,\nu,u_0,u^{\rm tr}_T$ are arguments; $Du\in L^1$ is part of the bounded-variation datum.
- **Representatives.** $m$, $u$ are functions; the conditions on $m$ hold almost everywhere.

**Point for the author.** Is "all terms well-defined" (l. 338, 341–346) exactly "the negative part of the first integrand is integrable"? The other four terms are finite for any $u\in BV$ and continuous $m_0$, $\mu$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.IsVISolution`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.IsVISolution {d : ℕ} (T : ℝ)
  (H : TimeDependentMFGChallenge.SpaceTime d → TimeDependentMFGChallenge.Point d → ℝ → ℝ)
  (DpH :
    TimeDependentMFGChallenge.SpaceTime d →
      TimeDependentMFGChallenge.Point d → ℝ → TimeDependentMFGChallenge.Point d)
  (m₀ uT : TimeDependentMFGChallenge.Field d) (m u : TimeDependentMFGChallenge.STField d)
  (Du : TimeDependentMFGChallenge.STGradient d)
  (ν : MeasureTheory.SignedMeasure (TimeDependentMFGChallenge.SpaceTime d))
  (u0 uEnd : TimeDependentMFGChallenge.Field d) : Prop
```

## Lean dependencies

- [[GU-BV-Function]]
- [[GU-Cylinder]]
- [[GU-Signed-Integral]]
- [[GU-Test-Function]]
- [[GU-Unit-Cube]]
- [[GU-VI-Test-Pair]]
<!-- generated:end -->
