---
type: "theorem"
title: "The one-dimensional Lax–Friedrichs type scheme is monotone (monotonicity only)"
summary: "If H is L-Lipschitz and (dt/dx) L / 2 <= theta <= 1/2, the Lax-Friedrichs type update for u_t + H(u_x) = 0 is nondecreasing in its three values, and the grid operator satisfies the monotonicity condition at grid points of positive time."
tags: ["numerics", "finite-differences", "hamilton-jacobi"]
aliases: []
lean: ["NumericsBase.Schemes.laxFriedrichs1D_eq_zero_iff", "NumericsBase.Schemes.laxFriedrichs1DUpdate_mono", "NumericsBase.Schemes.laxFriedrichs1DOperator_isMonotoneScheme"]
challenge: "Challenges.NumericsBase.Schemes.SchemeExamples"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $H : \mathbb{R} \to \mathbb{R}$, $\theta \in \mathbb{R}$, and let $\mathrm{lf}$ be the update of the [[Lax-Friedrichs-Scheme-1D]].

1. **The scheme solved for the new value.** If $\Delta x \ne 0$ and $\Delta t \ne 0$, then for all reals $U_{j-1}, U_j, U_{j+1}, U^{\mathrm{new}}$, with $\lambda = \Delta t / \Delta x$,
$$
\frac{U^{\mathrm{new}} - U_j}{\Delta t} + H\Bigl( \frac{U_{j+1} - U_{j-1}}{2 \Delta x} \Bigr) - \frac{\theta}{\lambda}\, \frac{U_{j+1} - 2 U_j + U_{j-1}}{\Delta x} = 0 \iff U^{\mathrm{new}} = \mathrm{lf}(U_{j-1}, U_j, U_{j+1}).
$$
2. **Monotone update.** If $H$ is $L$-Lipschitz, $\Delta x > 0$, $\Delta t > 0$ and
$$
\frac{\Delta t}{2 \Delta x} L \le \theta \le \frac12,
$$
then $\mathrm{lf}$ is nondecreasing in each of its three arguments.
3. **Monotone scheme.** If $H$ is $L$-Lipschitz, $\theta \le 1/2$, and for every $k$, $\Delta x_k > 0$, $\Delta t_k > 0$ and $\frac{\Delta t_k}{2 \Delta x_k} L \le \theta$, then the grid operators $M_k$ of [[Lax-Friedrichs-Scheme-1D]] on the grids of [[Upwind-Scheme]] are monotone on $\{ z_1 > 0 \}$ in the sense of [[Approximation-Scheme-Conditions]].

The title's restriction: the book also says that locality and consistency hold; those are not stated here.

## Why it matters

Monotonicity is the condition of [[Monotone-Scheme-Convergence]] that constrains the mesh: it holds once $\theta \in (0, 1/2]$ is fixed and $\lambda = \Delta t / \Delta x$ is small enough.

## Proof idea

Item 1 is algebra. In item 2 the coefficient of $U_j$ is $1 - 2\theta \ge 0$; moving $U_{j+1}$ up by $\delta \ge 0$ raises $\theta U_{j+1}$ by $\theta \delta$ and changes $\Delta t\, H(\cdot)$ by at most $\Delta t\, L \delta / (2 \Delta x) \le \theta \delta$, and likewise for $U_{j-1}$. Item 3 follows as in [[Upwind-Scheme-Monotone]].

## Fidelity

1. Tran (2021), Example 3.18, label `example:HJ 1D scheme`, `chapter3-HJ.tex`, lines 960–1001: the scheme at lines 979–982, the update at lines 987–990, and the condition (3.36) at lines 991–998.
2. Differences from the book:
   - **Monotonicity only.** The book says that the density, locality and consistency conditions hold (lines 977 and 984); they are not formalized here, and this note proves less than the example.
   - The book's condition is $\frac{\lambda_x}{2} \lVert H' \rVert_{L^\infty} < \theta < \frac12$, with strict inequalities and $\lambda_x$ fixed. Here the inequalities are not strict and $L$ is any Lipschitz constant of $H$; for $H \in \mathrm{Lip}(\mathbb{R})$ the smallest one is $\lVert H' \rVert_{L^\infty}$, so the book's condition implies this one, which is more general. The mesh ratio may vary with $k$.
3. Vacuity check: satisfiable, for example by $H(p) = \lvert p \rvert$, $L = 1$, $\theta = 1/4$, $\Delta x_k = 1/(k + 1)$, $\Delta t_k = \Delta x_k / 2$. Junk values: item 1 assumes the mesh sizes nonzero; items 2 and 3 assume them positive.
4. Misprints: row 9 of `paper_registry/misprints/Tran2021.md` concerns only the labels.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.Schemes.SchemeExamples`

**Lean:** `NumericsBase.Schemes.laxFriedrichs1D_eq_zero_iff`, in `NumericsBase.Schemes.SchemeExamples`

```lean
NumericsBase.Schemes.laxFriedrichs1D_eq_zero_iff {H : ℝ → ℝ} {Δx Δt θ uLeft uCurr uRight uNext : ℝ}
  (hΔx : Δx ≠ 0) (hΔt : Δt ≠ 0) :
  (uNext - uCurr) / Δt + H ((uRight - uLeft) / (2 * Δx)) -
        θ / (Δt / Δx) * ((uRight - 2 * uCurr + uLeft) / Δx) =
      0 ↔
    uNext = NumericsBase.Schemes.laxFriedrichs1DUpdate H Δx Δt θ uLeft uCurr uRight
```

**Proof record:** [[Lax-Friedrichs-Scheme-1D-Monotone.proof]]

## Lean dependencies

- [[Approximation-Scheme-Conditions]]
- [[Lax-Friedrichs-Scheme-1D]]
- [[Upwind-Scheme]]
<!-- generated:end -->
