---
type: "definition"
title: "Lax–Friedrichs type scheme for a one-dimensional Hamilton–Jacobi equation"
summary: "For u_t + H(u_x) = 0, the update U_j^{n+1} = (1 - 2 theta) U_j^n + theta (U_{j+1}^n + U_{j-1}^n) - dt H((U_{j+1}^n - U_{j-1}^n) / (2 dx)), and the grid operator M_k u(z) = (u(z) minus that update of the values one time step earlier) / dt_k."
tags: ["numerics", "finite-differences", "hamilton-jacobi"]
aliases: []
lean: ["NumericsBase.Schemes.laxFriedrichs1DUpdate", "NumericsBase.Schemes.laxFriedrichs1DOperator"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Points of $\mathbb{R}^2$ are $z = (z_0, z_1)$, space then time, and $e_0, e_1$ are the unit vectors. Let $H : \mathbb{R} \to \mathbb{R}$ and $\theta \in \mathbb{R}$.

- For $\Delta x, \Delta t \in \mathbb{R}$, the **Lax–Friedrichs type update** of the values $U_{j-1}, U_j, U_{j+1}$ is
$$
\mathrm{lf}(U_{j-1}, U_j, U_{j+1}) = (1 - 2\theta) U_j + \theta (U_{j+1} + U_{j-1}) - \Delta t\, H\Bigl( \frac{U_{j+1} - U_{j-1}}{2 \Delta x} \Bigr),
$$
with Lean's convention for division by $0$.
- For mesh sizes $\Delta x_k, \Delta t_k$, the **grid operator** is
$$
M_k u(z) = \frac{u(z) - \mathrm{lf}\bigl(u(z - \Delta x_k e_0 - \Delta t_k e_1),\ u(z - \Delta t_k e_1),\ u(z + \Delta x_k e_0 - \Delta t_k e_1)\bigr)}{\Delta t_k},
$$
with the update taken at $\Delta x = \Delta x_k$, $\Delta t = \Delta t_k$.

It is used on the grid of [[Upwind-Scheme]]. At $z = (j \Delta x_k, (m + 1) \Delta t_k)$, with $U_j^m = u(j \Delta x_k, m \Delta t_k)$ and $\Delta x_k, \Delta t_k \ne 0$, $M_k u(z) = 0$ is the scheme
$$
\frac{U_j^{m+1} - U_j^m}{\Delta t_k} + H\Bigl( \frac{U_{j+1}^m - U_{j-1}^m}{2 \Delta x_k} \Bigr) = \frac{\theta}{\lambda_k} \, \frac{U_{j+1}^m - 2 U_j^m + U_{j-1}^m}{\Delta x_k}, \qquad \lambda_k = \frac{\Delta t_k}{\Delta x_k}.
$$

## Why it matters

It is a monotone scheme for $u_t + H(u_x) = 0$ when $\lambda_k \lVert H' \rVert_\infty / 2 \le \theta \le 1/2$ ([[Lax-Friedrichs-Scheme-1D-Monotone]]); the term with $\theta$ is a numerical viscosity.

## Behaviour

For $H = 0$ and $\theta = 1/2$ the update is the average $(U_{j+1} + U_{j-1})/2$, which is monotone; for $\theta > 1/2$ the coefficient $1 - 2\theta$ of $U_j$ is negative and monotonicity fails.

## Fidelity

1. Tran (2021), Example 3.18, label `example:HJ 1D scheme`, `chapter3-HJ.tex`: the scheme at lines 979–982 and the update `eq: HJ 1D scheme 1` at lines 987–990.
2. Differences from the book:
   - The book fixes $\lambda_x = \Delta t / \Delta x$ independent of $k$; the operator here takes any mesh sequences, and the theorem's hypotheses bound $\lambda_k$ for each $k$.
   - The operator is the book's scheme solved for the new value and divided by $\Delta t_k$; the equivalence is `NumericsBase.Schemes.laxFriedrichs1D_eq_zero_iff` ([[Lax-Friedrichs-Scheme-1D-Monotone]]).
   - **Junk values.** Divisions by $\Delta x = 0$ or $\Delta t_k = 0$ are Lean's $0$; the theorems assume positive mesh sizes.
3. Vacuity check: no hypotheses.
4. The definitions were moved unchanged from `NumericsBase.Schemes.SchemeExamples` to `NumericsBase.Spec.Schemes.SchemeExamples` on 10 December 2026 (`docs/SPEC_CHANGES.md`).
5. Misprints: row 9 of `paper_registry/misprints/Tran2021.md` (the label `HJ 1D scheme` is used twice) concerns only the labels.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `NumericsBase.Schemes.laxFriedrichs1DUpdate`, in `NumericsBase.Spec.Schemes.SchemeExamples`

```lean
NumericsBase.Schemes.laxFriedrichs1DUpdate (H : ℝ → ℝ) (Δx Δt θ uLeft uCurr uRight : ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
