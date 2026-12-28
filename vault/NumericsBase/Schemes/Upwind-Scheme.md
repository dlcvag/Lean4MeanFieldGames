---
type: "definition"
title: "Upwind scheme for the one-dimensional transport equation"
summary: "On the space-time grid of points (j dx_k, m dt_k), the upwind scheme for u_t + c u_x = 0 updates U_j^{n+1} = (1 - c dt/dx) U_j^n + (c dt/dx) U_{j-1}^n, and its operator M_k u(z) is (u(z) minus that update of the values one time step earlier) divided by dt_k."
tags: ["numerics", "finite-differences", "hamilton-jacobi"]
aliases: []
lean: ["NumericsBase.Schemes.grid1D", "NumericsBase.Schemes.upwindUpdate", "NumericsBase.Schemes.upwindOperator"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Points of $\mathbb{R}^2$ are written $z = (z_0, z_1)$, with $z_0$ the space variable and $z_1$ the time variable. Let $\Delta x_k, \Delta t_k$ ($k \in \mathbb{N}$) be real numbers.

- The **space–time grid** is $X_k = \{ (j \Delta x_k, m \Delta t_k) : j \in \mathbb{Z},\ m \in \mathbb{N} \}$.
- For $c, \Delta x, \Delta t \in \mathbb{R}$, the **upwind update** of the values $U_{j-1}, U_j$ is
$$
\mathrm{up}(U_{j-1}, U_j) = \Bigl(1 - c \frac{\Delta t}{\Delta x}\Bigr) U_j + c \frac{\Delta t}{\Delta x} U_{j-1},
$$
with Lean's convention $\Delta t / 0 = 0$.
- The **upwind operator** on a function $u : \mathbb{R}^2 \to \mathbb{R}$ is
$$
M_k u(z) = \frac{u(z) - \mathrm{up}\bigl(u(z - \Delta x_k e_0 - \Delta t_k e_1),\ u(z - \Delta t_k e_1)\bigr)}{\Delta t_k},
$$
the update taken with $\Delta x = \Delta x_k$ and $\Delta t = \Delta t_k$, and $e_0, e_1$ the unit vectors.

At a grid point $z = (j \Delta x_k, (m + 1) \Delta t_k)$, writing $U_j^m = u(j \Delta x_k, m \Delta t_k)$, and for $\Delta x_k, \Delta t_k \ne 0$, $M_k u(z) = 0$ is the scheme
$$
\frac{U_j^{m+1} - U_j^m}{\Delta t_k} + c\, \frac{U_j^m - U_{j-1}^m}{\Delta x_k} = 0 .
$$

## Why it matters

It is the first example of a finite-difference scheme for a Hamilton–Jacobi equation, $u_t + c u_x = 0$. Under the CFL condition $c \Delta t / \Delta x \le 1$ the update is a convex combination and the scheme is monotone ([[Upwind-Scheme-Monotone]]), one of the conditions of [[Approximation-Scheme-Conditions]].

## Behaviour

With $c \Delta t / \Delta x = 1$ the update is $U_j^{m+1} = U_{j-1}^m$: the values are shifted one cell to the right per step, the exact solution $u_0(x - ct)$ on the grid. With $c \Delta t / \Delta x = 2$ it is $U_j^{m+1} = -U_j^m + 2 U_{j-1}^m$, which is not monotone in $U_j^m$.

## Fidelity

1. Tran (2021), Example 3.17, `chapter3-HJ.tex`: the grid at line 911, the scheme at lines 923–926, and the update `eq:transport scheme 1` at lines 929–931.
2. Differences from the book:
   - The book fixes mesh sizes for each $k$ and writes points as $(x, t)$; here the mesh sizes are sequences and the coordinates are numbered $0$ (space) and $1$ (time).
   - The book writes the scheme on the grid; the operator here is the book's scheme solved for the new value and divided by $\Delta t_k$, defined at every point of $\mathbb{R}^2$ and used at grid points of positive time, where the earlier values are grid values. The equivalence with the book's form is `NumericsBase.Schemes.upwind_eq_zero_iff` ([[Upwind-Scheme-Monotone]]).
   - **Junk values.** For $\Delta x = 0$ or $\Delta t_k = 0$ the divisions are Lean's $0$; the theorems assume $\Delta x_k, \Delta t_k > 0$.
3. Vacuity check: no hypotheses; the example under Behaviour shows what the update does.
4. The definitions were moved unchanged from `NumericsBase.Schemes.SchemeExamples` to `NumericsBase.Spec.Schemes.SchemeExamples` on 10 December 2026 (`docs/SPEC_CHANGES.md`).
5. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Example 3.17.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `NumericsBase.Schemes.grid1D`, in `NumericsBase.Spec.Schemes.SchemeExamples`

```lean
NumericsBase.Schemes.grid1D (Δx Δt : ℕ → ℝ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2))
```

## Lean dependencies

None with notes.
<!-- generated:end -->
