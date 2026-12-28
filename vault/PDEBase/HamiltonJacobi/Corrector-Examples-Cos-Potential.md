---
type: "definition"
title: "The potential 1 - cos(4 pi y) and the explicit correctors of Examples 4.42 and 4.43"
summary: "The potential V(y) = 1 - cos(4 pi y), its primitive y - sin(4 pi y)/(4 pi), and the explicit periodic functions v1 and v2 = v1(. + 1/2) of Examples 4.42 and 4.43."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.correctorPotentialCos", "PDEBase.HamiltonJacobi.cosPrim", "PDEBase.HamiltonJacobi.correctorEx2V1", "PDEBase.HamiltonJacobi.correctorEx2V2", "PDEBase.HamiltonJacobi.correctorEx3V1", "PDEBase.HamiltonJacobi.correctorEx3V2"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

All functions are from $\mathbb{R}$ to $\mathbb{R}$; $\operatorname{fract}(x) = x - \lfloor x \rfloor \in [0, 1)$.

1. The potential $V(y) = 1 - \cos(4\pi y)$.
2. Its primitive vanishing at $0$, $P(y) = y - \sin(4\pi y)/(4\pi)$, so that $P' = V$ and $P(y) = \int_0^y V$.
3. Example 4.42: $v_1(y) = P\bigl(\lvert \operatorname{fract}(y + \tfrac12) - \tfrac12 \rvert\bigr)$, and $v_2(y) = v_1(y + \tfrac12)$.
4. Example 4.43, for real parameters $p$ and $\bar y$: with $r = \operatorname{fract}(y - (\bar y - 1)) + (\bar y - 1) \in [\bar y - 1, \bar y)$, the representative of $y$ modulo $1$ in that interval, $v_1(y) = P(r) - p r$ if $r \ge 0$ and $v_1(y) = -P(r) - p r$ if $r < 0$, and $v_2(y) = v_1(y + \tfrac12)$.

## Why it matters

These are the explicit solutions with which the book shows that solutions of the cell problem are not unique, even up to additive constants ([[Cell-Problem-Nonuniqueness-Examples]]).

## Behaviour

$\lvert \operatorname{fract}(y + \tfrac12) - \tfrac12 \rvert$ is the distance from $y$ to the nearest integer, so on $[-\tfrac12, \tfrac12]$ the function of item 3 is $v_1(y) = P(\lvert y \rvert)$, which is $\int_0^y V$ for $y \ge 0$ and $-\int_0^y V$ for $y \le 0$ (since $P$ is odd), extended $1$-periodically: the book's formula. In item 4, on $[\bar y - 1, \bar y)$ the function is the book's $\pm \int_0^y V - p y$, extended $1$-periodically. The definitions make sense for every $p$ and $\bar y$; the properties claimed in Example 4.43 need $0 < p < 1$ and the balancing choice of $\bar y$, which are hypotheses of the theorem.

## Fidelity

1. Tran (2021), Example 4.42, label `ex: nonuniqueness cell 2`, `chapter-periodic.tex`, lines 2773–2822 (the potential at line 2780, $v_1$ at lines 2800–2808, $v_2$ at lines 2813–2816), and Example 4.43, label `ex: nonuniqueness cell 3`, lines 2827–2863 ($v_1$ at lines 2840–2850, $v_2$ at lines 2853–2857).
2. Differences from the book:
   - The Lean names are `correctorPotentialCos` ($V$), `cosPrim` ($P$), `correctorEx2V1` and `correctorEx2V2` (Example 4.42), and `correctorEx3V1 p ybar` and `correctorEx3V2 p ybar` (Example 4.43).
   - The book defines $v_1$ on one period and says "extend $v_1$ to $\mathbb{R}$ in the periodic way"; the Lean writes the periodic extension directly with $\operatorname{fract}$. The book writes $\int_0^y V(x)\,dx$, which the Lean writes in closed form as $P(y)$; for Example 4.42 the book also gives the closed form.
   - For Example 4.43 the book's two pieces are on the closed intervals $[0, \bar y]$ and $[\bar y - 1, 0]$; the Lean uses the half-open period $[\bar y - 1, \bar y)$ and the sign of $r$. The two agree at $r = 0$ (both pieces give $0$) and at $\bar y$ by periodicity, which is part of the continuity proved in the example.
3. Vacuity check: no junk value: $\operatorname{fract}$, $\sin$, $\cos$ and division by $4\pi \neq 0$ are total and exact, and the `if` is decided by the sign of a real number. The integrals of the book are replaced by a closed-form primitive.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns these examples.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.correctorPotentialCos`, in `PDEBase.Spec.HamiltonJacobi.CorrectorExamples`

```lean
PDEBase.HamiltonJacobi.correctorPotentialCos (y : ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
