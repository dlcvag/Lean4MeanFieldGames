---
type: "definition"
title: "Lax–Friedrichs type scheme for a two-dimensional Hamilton–Jacobi equation"
summary: "On the grid of points (j dx_k, l dy_k, m dt_k), the update for u_t + H(u_x, u_y) = 0 is (1 - 4 theta) U + theta (sum of the four neighbours) - dt H(centred differences), and M_k u(z) is (u(z) minus that update one time step earlier) / dt_k."
tags: ["numerics", "finite-differences", "hamilton-jacobi"]
aliases: []
lean: ["NumericsBase.Schemes.grid2D", "NumericsBase.Schemes.laxFriedrichs2DUpdate", "NumericsBase.Schemes.laxFriedrichs2DOperator"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Points of $\mathbb{R}^3$ are $z = (z_0, z_1, z_2)$, with $z_0, z_1$ the space variables and $z_2$ time, and $e_0, e_1, e_2$ are the unit vectors. Let $H : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, $\theta \in \mathbb{R}$, and mesh sizes $\Delta x_k, \Delta y_k, \Delta t_k$.

- The **grid** is $X_k = \{ (j \Delta x_k, l \Delta y_k, m \Delta t_k) : j, l \in \mathbb{Z},\ m \in \mathbb{N} \}$.
- For $\Delta x, \Delta y, \Delta t \in \mathbb{R}$, the **update** of the values $U_L, U_R, U_D, U_U$ (left, right, down, up) and $U_C$ (centre) is
$$
(1 - 4\theta) U_C + \theta (U_R + U_L + U_U + U_D) - \Delta t\, H\Bigl( \frac{U_R - U_L}{2 \Delta x}, \frac{U_U - U_D}{2 \Delta y} \Bigr),
$$
with Lean's convention for division by $0$.
- The **grid operator** $M_k u(z)$ is $u(z)$ minus this update of the values of $u$ at $z - \Delta t_k e_2$ shifted by $\mp \Delta x_k e_0$ (left, right), $\mp \Delta y_k e_1$ (down, up) and not shifted (centre), all divided by $\Delta t_k$; the update is taken at $\Delta x_k, \Delta y_k, \Delta t_k$.

At a grid point of positive time and for positive mesh sizes, $M_k u(z) = 0$ is the book's scheme with $\lambda_x = \Delta t_k / \Delta x_k$ and $\lambda_y = \Delta t_k / \Delta y_k$:
$$
\frac{U_{j,l}^{m+1} - U_{j,l}^m}{\Delta t_k} + H\Bigl( \frac{U_{j+1,l}^m - U_{j-1,l}^m}{2 \Delta x_k}, \frac{U_{j,l+1}^m - U_{j,l-1}^m}{2 \Delta y_k} \Bigr) = \frac{\theta}{\lambda_x} \frac{U_{j+1,l}^m - 2 U_{j,l}^m + U_{j-1,l}^m}{\Delta x_k} + \frac{\theta}{\lambda_y} \frac{U_{j,l+1}^m - 2 U_{j,l}^m + U_{j,l-1}^m}{\Delta y_k}.
$$

## Why it matters

It is the two-dimensional form of [[Lax-Friedrichs-Scheme-1D]], monotone under the condition of [[Lax-Friedrichs-Scheme-2D-Monotone]].

## Behaviour

For $H = 0$ and $\theta = 1/4$ the update is the average of the four neighbours; for $\theta > 1/4$ the coefficient of the centre is negative.

## Fidelity

1. Tran (2021), Example 3.19, label `example:HJ 2D scheme`, `chapter3-HJ.tex`: the grid at line 1024 and the scheme at lines 1029–1033.
2. Differences from the book:
   - The book does not write the update solved for $U_{j,l}^{n+1}$; it is the scheme multiplied by $\Delta t$, and the equivalence is `NumericsBase.Schemes.laxFriedrichs2D_eq_zero_iff` ([[Lax-Friedrichs-Scheme-2D-Monotone]]).
   - The book fixes $\lambda_x$ and $\lambda_y$ independent of $k$; here the mesh sizes are arbitrary sequences.
   - **Junk values.** Divisions by a zero mesh size are Lean's $0$; the theorems assume positive mesh sizes.
3. Vacuity check: no hypotheses.
4. The definitions were moved unchanged from `NumericsBase.Schemes.SchemeExamples` to `NumericsBase.Spec.Schemes.SchemeExamples` on 10 December 2026 (`docs/SPEC_CHANGES.md`).
5. Misprints: row 9 of `paper_registry/misprints/Tran2021.md` concerns only the labels of Examples 3.18 and 3.19.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `NumericsBase.Schemes.grid2D`, in `NumericsBase.Spec.Schemes.SchemeExamples`

```lean
NumericsBase.Schemes.grid2D (Δx Δy Δt : ℕ → ℝ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin 3))
```

## Lean dependencies

None with notes.
<!-- generated:end -->
