---
type: "theorem"
title: "The two-dimensional Lax–Friedrichs type scheme is monotone (monotonicity only)"
summary: "If H(p, q) is Lx-Lipschitz in p and Ly-Lipschitz in q, and max((dt/dx) Lx / 2, (dt/dy) Ly / 2) <= theta <= 1/4, the two-dimensional Lax-Friedrichs type update is nondecreasing in its five values and the grid operator satisfies the monotonicity condition at grid points of positive time."
tags: ["numerics", "finite-differences", "hamilton-jacobi"]
aliases: []
lean: ["NumericsBase.Schemes.laxFriedrichs2D_eq_zero_iff", "NumericsBase.Schemes.laxFriedrichs2DUpdate_mono", "NumericsBase.Schemes.laxFriedrichs2DOperator_isMonotoneScheme"]
challenge: "Challenges.NumericsBase.Schemes.SchemeExamples"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $H : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, $\theta \in \mathbb{R}$, and let the update and operators be those of the [[Lax-Friedrichs-Scheme-2D]].

1. **The scheme solved for the new value.** If $\Delta x, \Delta y, \Delta t \ne 0$, then the book's scheme
$$
\frac{U^{\mathrm{new}} - U_C}{\Delta t} + H\Bigl( \frac{U_R - U_L}{2 \Delta x}, \frac{U_U - U_D}{2 \Delta y} \Bigr) - \Bigl( \frac{\theta}{\lambda_x} \frac{U_R - 2 U_C + U_L}{\Delta x} + \frac{\theta}{\lambda_y} \frac{U_U - 2 U_C + U_D}{\Delta y} \Bigr) = 0,
$$
with $\lambda_x = \Delta t / \Delta x$ and $\lambda_y = \Delta t / \Delta y$, holds exactly when $U^{\mathrm{new}}$ is the update of $U_L, U_R, U_D, U_U, U_C$.
2. **Monotone update.** If $H(\cdot, q)$ is $L_x$-Lipschitz for every $q$, $H(p, \cdot)$ is $L_y$-Lipschitz for every $p$, $\Delta x, \Delta y, \Delta t > 0$, and
$$
\frac{\Delta t}{2 \Delta x} L_x \le \theta, \qquad \frac{\Delta t}{2 \Delta y} L_y \le \theta, \qquad \theta \le \frac14,
$$
then the update is nondecreasing in each of its five arguments.
3. **Monotone scheme.** Under the same conditions on $H$, $\theta \le 1/4$, and for every $k$ positive mesh sizes with $\frac{\Delta t_k}{2 \Delta x_k} L_x \le \theta$ and $\frac{\Delta t_k}{2 \Delta y_k} L_y \le \theta$, the grid operators $M_k$ are monotone on $\{ z \in \mathbb{R}^3 : z_2 > 0 \}$ (positive time) in the sense of [[Approximation-Scheme-Conditions]].

The title's restriction: the book also asserts consistency; that is not stated here.

## Why it matters

It extends [[Lax-Friedrichs-Scheme-1D-Monotone]] to two space dimensions, where the centre coefficient $1 - 4\theta$ forces $\theta \le 1/4$.

## Proof idea

As in one dimension: the centre coefficient is $1 - 4\theta \ge 0$, and each neighbour's coefficient $\theta$ dominates the change of $\Delta t\, H$, which is at most $\Delta t\, L_x / (2 \Delta x)$ or $\Delta t\, L_y / (2 \Delta y)$ per unit change of that neighbour.

## Fidelity

1. Tran (2021), Example 3.19, label `example:HJ 2D scheme`, `chapter3-HJ.tex`, lines 1008–1039: the scheme at lines 1029–1033 and the condition (3.37) at lines 1034–1038.
2. Differences from the book:
   - **Monotonicity only.** The book says the scheme is monotone and consistent under (3.37) and that the density condition holds (line 1027); consistency and density are not formalized here, and this note proves less than the example.
   - The book's condition is $\max\{ \frac{\lambda_x}{2} \lVert H_x \rVert_{L^\infty}, \frac{\lambda_y}{2} \lVert H_y \rVert_{L^\infty} \} < \theta < \frac14$, where $H_x$ and $H_y$ are the partial derivatives of $H$ in its two arguments. Here the inequalities are not strict and $L_x$, $L_y$ are Lipschitz constants in each argument, which the sup norms of the partial derivatives are for Lipschitz $H$; so the book's condition implies this one. The mesh ratios may vary with $k$.
3. Vacuity check: satisfiable, for example by $H(p, q) = \lvert p \rvert - \lvert q \rvert$, $L_x = L_y = 1$, $\theta = 1/4$, $\Delta x_k = \Delta y_k = 1/(k + 1)$, $\Delta t_k = \Delta x_k / 2$.
4. Misprints: row 9 of `paper_registry/misprints/Tran2021.md` concerns only the labels.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.Schemes.SchemeExamples`

**Lean:** `NumericsBase.Schemes.laxFriedrichs2D_eq_zero_iff`, in `NumericsBase.Schemes.SchemeExamples`

```lean
NumericsBase.Schemes.laxFriedrichs2D_eq_zero_iff {H : ℝ → ℝ → ℝ}
  {Δx Δy Δt θ uLeft uRight uDown uUp uCurr uNext : ℝ} (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0) (hΔt : Δt ≠ 0) :
  (uNext - uCurr) / Δt + H ((uRight - uLeft) / (2 * Δx)) ((uUp - uDown) / (2 * Δy)) -
        (θ / (Δt / Δx) * ((uRight - 2 * uCurr + uLeft) / Δx) +
          θ / (Δt / Δy) * ((uUp - 2 * uCurr + uDown) / Δy)) =
      0 ↔
    uNext = NumericsBase.Schemes.laxFriedrichs2DUpdate H Δx Δy Δt θ uLeft uRight uDown uUp uCurr
```

**Proof record:** [[Lax-Friedrichs-Scheme-2D-Monotone.proof]]

## Lean dependencies

- [[Approximation-Scheme-Conditions]]
- [[Lax-Friedrichs-Scheme-2D]]
<!-- generated:end -->
