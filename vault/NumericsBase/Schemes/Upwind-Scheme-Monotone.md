---
type: "theorem"
title: "The upwind scheme is monotone under the CFL condition (monotonicity only)"
summary: "For c >= 0 and c dt/dx <= 1 the upwind update is a convex combination, nondecreasing in both values, the upwind grid operator satisfies the monotonicity condition at grid points of positive time, and the scheme equals a centred scheme with numerical viscosity c dx/2."
tags: ["numerics", "finite-differences", "hamilton-jacobi"]
aliases: []
lean: ["NumericsBase.Schemes.upwind_eq_zero_iff", "NumericsBase.Schemes.upwindUpdate_convex_weights", "NumericsBase.Schemes.upwindUpdate_mono", "NumericsBase.Schemes.upwind_eq_centered_sub_viscosity", "NumericsBase.Schemes.upwindOperator_isMonotoneScheme"]
challenge: "Challenges.NumericsBase.Schemes.SchemeExamples"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $c \in \mathbb{R}$ and let $\mathrm{up}$ be the update of the [[Upwind-Scheme]], for mesh sizes $\Delta x, \Delta t$.

1. **The scheme solved for the new value.** If $\Delta x \ne 0$ and $\Delta t \ne 0$, then for all reals $U_{j-1}, U_j, U^{\mathrm{new}}$,
$$
\frac{U^{\mathrm{new}} - U_j}{\Delta t} + c\, \frac{U_j - U_{j-1}}{\Delta x} = 0 \iff U^{\mathrm{new}} = \mathrm{up}(U_{j-1}, U_j).
$$
2. **Convex combination.** If $c \ge 0$, $\Delta x > 0$, $\Delta t > 0$ and $c \Delta t / \Delta x \le 1$, the weights $1 - c\Delta t/\Delta x$ and $c \Delta t / \Delta x$ are nonnegative and sum to $1$, and $\mathrm{up}$ is nondecreasing in each of its two arguments.
3. **Numerical viscosity.** If $\Delta x \ne 0$ and $\Delta t \ne 0$, then for all reals $U_{j-1}, U_j, U_{j+1}, U^{\mathrm{new}}$,
$$
\frac{U^{\mathrm{new}} - U_j}{\Delta t} + c\, \frac{U_j - U_{j-1}}{\Delta x}
= \frac{U^{\mathrm{new}} - U_j}{\Delta t} + c\, \frac{U_{j+1} - U_{j-1}}{2 \Delta x} - \frac{c \Delta x}{2}\, \frac{U_{j+1} - 2 U_j + U_{j-1}}{\Delta x^2}.
$$
4. **Monotonicity of the scheme.** If $c \ge 0$ and, for every $k$, $\Delta x_k > 0$, $\Delta t_k > 0$ and $c \Delta t_k / \Delta x_k \le 1$, then the upwind operators $M_k$ on the grids $X_k$ of [[Upwind-Scheme]] are monotone on $\{ z \in \mathbb{R}^2 : z_1 > 0 \}$ (the times $t > 0$) in the sense of [[Approximation-Scheme-Conditions]].

The title's restriction: the book also says that the scheme satisfies the density, locality and consistency conditions; those are not stated here.

## Why it matters

Monotonicity is the condition of [[Monotone-Scheme-Convergence]] that fails when the CFL condition $c \Delta t / \Delta x \le 1$ fails, and item 3 shows the scheme as a centred scheme plus a numerical viscosity $\frac{c \Delta x}{2} u_{xx}$.

## Proof idea

Items 1 and 3 are algebra. Under the CFL condition both weights are nonnegative, so the update is nondecreasing in each value. For item 4, if $u \ge v$ on the grid with equality at a grid point $z$ of positive time, the values one step earlier are grid values, so the update of $u$ is at least that of $v$, and $M_k u(z) = (u(z) - \mathrm{up}_u)/\Delta t_k \le M_k v(z)$.

## Fidelity

1. Tran (2021), Example 3.17, `chapter3-HJ.tex`, lines 895–952: the scheme at lines 923–926, the update (3.33) at lines 929–931, the condition (3.34) at lines 932–936, and the numerical viscosity form at lines 942–949.
2. Differences from the book:
   - **Monotonicity only.** The book says that the density condition holds when the mesh sizes tend to $0$ (line 913) and that the locality and consistency conditions hold "by our choices" (line 927). Those claims are not formalized; this note proves less than the example, namely the algebraic facts and the monotonicity of the scheme.
   - The book takes $c > 0$; here $c \ge 0$. The book notes that without (3.34) the scheme may blow up (line 938); that remark is not formalized.
   - The book's (3.34) is written for fixed mesh sizes; here it is assumed for every $k$.
   - The domain of monotonicity is the open half-plane $t > 0$, at whose grid points the scheme is applied, as in the book.
3. Vacuity check: the hypotheses of item 4 hold, for example, for $c = 1$ and $\Delta x_k = \Delta t_k = 1/(k + 1)$. Junk values: the Lean form of item 1 assumes only $\Delta t \ne 0$, and that of item 3 only $\Delta x \ne 0$. In the other cases the divisions are Lean's $0$ and the Lean identities still hold (with $\Delta x = 0$ in item 1 both sides say $U^{\mathrm{new}} = U_j$; with $\Delta t = 0$ in item 3 the same term appears on both sides), but they no longer express the book's scheme, so the Statement assumes both mesh sizes nonzero.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Example 3.17.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.Schemes.SchemeExamples`

**Lean:** `NumericsBase.Schemes.upwind_eq_zero_iff`, in `NumericsBase.Schemes.SchemeExamples`

```lean
NumericsBase.Schemes.upwind_eq_zero_iff {c Δx Δt uPrev uCurr uNext : ℝ} (hΔt : Δt ≠ 0) :
  (uNext - uCurr) / Δt + c * ((uCurr - uPrev) / Δx) = 0 ↔
    uNext = NumericsBase.Schemes.upwindUpdate c Δx Δt uPrev uCurr
```

**Proof record:** [[Upwind-Scheme-Monotone.proof]]

## Lean dependencies

- [[Approximation-Scheme-Conditions]]
- [[Upwind-Scheme]]
<!-- generated:end -->
