---
type: "definition"
title: "Viscosity solution of a terminal value problem"
summary: "For a terminal value problem u_t + H(t, x, D_x u) = 0 on I x R^d, the test inequalities of viscosity sub- and supersolutions are reversed: at a local maximum of u - phi, phi_t + H(t, x, D_x phi) >= 0, and at a local minimum, phi_t + H(t, x, D_x phi) <= 0."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "differential-games"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsTerminalViscositySubsolution", "PDEBase.HamiltonJacobi.IsTerminalViscositySupersolution", "PDEBase.HamiltonJacobi.IsTerminalViscositySolution"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \ge 0$ be an integer, let $I \subseteq \mathbb{R}$ be a set of times, and let $H : \mathbb{R} \times \mathbb{R}^d \times (\mathbb{R}^d)^* \to \mathbb{R}$. Write $D\varphi(t_0, x_0)(1, 0)$ for the time derivative $\partial_t \varphi(t_0, x_0)$ and $D_x \varphi(t_0, x_0)$ for the spatial Fréchet derivative, a linear functional on $\mathbb{R}^d$. A function $u : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ is

- a **terminal-value viscosity subsolution** of $u_t + H(t, x, D_x u) = 0$ on $I \times \mathbb{R}^d$ if, for every $\varphi \in C^1(\mathbb{R} \times \mathbb{R}^d)$, every $t_0 \in I$ and every $x_0 \in \mathbb{R}^d$ at which $u - \varphi$ has a local maximum (in $\mathbb{R} \times \mathbb{R}^d$),
$$
\partial_t \varphi(t_0, x_0) + H\bigl(t_0, x_0, D_x \varphi(t_0, x_0)\bigr) \ge 0;
$$
- a **terminal-value viscosity supersolution** if, for every such $\varphi$, $t_0 \in I$ and $x_0$ at which $u - \varphi$ has a local minimum,
$$
\partial_t \varphi(t_0, x_0) + H\bigl(t_0, x_0, D_x \varphi(t_0, x_0)\bigr) \le 0;
$$
- a **terminal-value viscosity solution** if it is both.

The inequalities are the reverse of those of the initial-value notion [[Viscosity-Subsolution]] and [[Viscosity-Supersolution]] (Tran's Remark 3.2). Continuity, boundedness and the terminal condition $u(T, \cdot) = g$ are not part of the definition: the results that use it assume them separately.

## Why it matters

The values of a two-player zero-sum differential game are naturally functions of the starting time and are fixed at the final time $T$, so they solve terminal value problems. This is the notion in which they solve the Isaacs equations ([[Game-Values-Solve-Isaacs-Equations]]), and in which a Lipschitz solution with a Lipschitz Hamiltonian is represented as the lower value of a game ([[Terminal-Solution-Game-Representation]]).

## Behaviour

If $u$ is $C^1$ near a point $(t_0, x_0)$ with $t_0 \in I$ and $u_t + H(t, x, D_x u) = 0$ there, then $u$ passes both tests at that point: at a local maximum or minimum of $u - \varphi$ the derivatives of $u$ and $\varphi$ agree. For example, with $d = 1$, $I = (0, 1)$ and $H(t, x, p) = -p(1)$, the function $u(t, x) = x + t$ is a solution, while $u(t, x) = x - t$ is not even a subsolution: with $\varphi = u$, every point is a local maximum of $u - \varphi = 0$, and there $\partial_t \varphi + H = -1 - 1 < 0$.

## Fidelity

1. Tran (2021), Definition 3.1, label `def_viscosity_terminal`, `chapter3-HJ.tex`, lines 118–133, for the problem at lines 109–114; Remark 3.2, lines 137–139.
2. Differences from the book:
   - **Misprint.** The book writes $H(Du(x_0, t_0))$ in both inequalities. As recorded in row 8 of `paper_registry/misprints/Tran2021.md` and finding `TRAN-DEF-TEST-GRADIENT`, the meant reading is $H(x_0, D\varphi(x_0, t_0))$: the gradient of the test function, and the variable $x$ of the equation $u_t + H(x, Du) = 0$. The definition uses that reading.
   - The book defines the notion for $u \in \mathrm{BUC}(\mathbb{R}^n \times [0, T])$, includes the terminal inequalities $u(\cdot, T) \le g$ and $u(\cdot, T) \ge g$ in (a) and (b), and takes $I = (0, T)$. Here $u$ is any function, $I$ any set, and continuity, boundedness and the terminal condition are separate hypotheses of each theorem, which all take $I = (0, T)$, $u$ bounded and uniformly continuous on $[0, T] \times \mathbb{R}^d$, and $u(T, \cdot) = g$.
   - The book writes the variables as $(x, t)$, here $(t, x)$; it lets $H$ depend on $x$ and $p$, here on $t$, $x$ and $p$, with $p$ a linear functional (the theorems take $H$ independent of $t$ and identify functionals with vectors by the inner product).
   - The book tests with $\varphi \in C^1(\mathbb{R}^n \times (0, T))$ touching $u$ at a strict maximum or minimum with $u = \varphi$ there; here $\varphi$ is $C^1$ on all of $\mathbb{R} \times \mathbb{R}^d$ and the extremum is a local one, not necessarily strict. For $I = (0, T)$ the two are equivalent. By the time reversal $v(t, x) = u(T - t, x)$ (`PDEBase.HamiltonJacobi.isTerminalViscositySolution_iff_timeReverse`), $u$ is a terminal-value solution of $u_t + H = 0$ exactly when $v$ is an initial-value [[Viscosity-Solution]] of $v_t - H(T - t, x, D_x v) = 0$, and for that notion testing at strict local extrema with $u = \varphi$ there is equivalent ([[Viscosity-Strict-Test-Equivalence]]). A test function that is $C^1$ only on $\mathbb{R}^n \times (0, T)$ agrees near the point with a globally $C^1$ one, by a cutoff; this standard localization is not proved in Lean.
   - The local extremum is taken in $\mathbb{R} \times \mathbb{R}^d$, while the initial-value predicates take it relative to $I \times \mathbb{R}^d$. The two agree when $I$ is open, the only case any theorem uses.
3. Vacuity check: the predicates are satisfiable (for example $H = 0$ and $u = 0$), and not trivially: see the example under Behaviour. Since $\varphi$ is $C^1$ everywhere, every derivative in the definition is a genuine one. No integral or division appears.
4. The definitions were moved unchanged from `PDEBase.HamiltonJacobi.TerminalViscosity` to `PDEBase.Spec.HamiltonJacobi.TerminalViscosity` on 10 December 2026 (`docs/SPEC_CHANGES.md`).
5. Misprints: row 8 of `paper_registry/misprints/Tran2021.md`, used as described above.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsTerminalViscositySubsolution`, in `PDEBase.Spec.HamiltonJacobi.TerminalViscosity`

```lean
PDEBase.HamiltonJacobi.IsTerminalViscositySubsolution {d : ℕ} (I : Set ℝ)
  (H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
  (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
