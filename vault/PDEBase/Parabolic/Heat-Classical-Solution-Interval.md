---
type: "definition"
title: "Classical solution of the heat equation on an interval"
summary: "Four functions u, u_x, u_xx, u_t continuous on [0, T] × [a, b], recorded as derivative witnesses of u, with u_t − u_xx = f on (0, T) × (a, b). For a < b and T > 0 this is Evans's class C²₁ with the equation imposed for t < T; for other parameters it is only the literal bundle."
tags: ["pde", "parabolic", "heat-equation"]
aliases: []
lean: ["PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution", "PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution.mk", "PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution.value", "PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution.dx", "PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution.dxx", "PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution.dt"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["claude"]
---

## Statement

Let $a, b, T \in \mathbb{R}$ and let $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, a function of $(t, x)$ with time first. Write $Q = [0, T] \times [a, b]$. A **classical solution** of $u_t - u_{xx} = f$ on $Q$ consists of four functions $u, u_x, u_{xx}, u_t : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ such that:

1. $u$, $u_x$, $u_{xx}$ and $u_t$ are continuous on $Q$;
2. for every $t \in [0, T]$ and $x \in (a, b)$, the function $y \mapsto u(t, y)$ has derivative $u_x(t, x)$ at $x$, and $y \mapsto u_x(t, y)$ has derivative $u_{xx}(t, x)$ at $x$;
3. for every $t \in (0, T)$ and $x \in [a, b]$, the function $s \mapsto u(s, x)$ has derivative $u_t(t, x)$ at $t$;
4. $u_t(t, x) - u_{xx}(t, x) = f(t, x)$ for every $t \in (0, T)$ and $x \in (a, b)$.

The function $u$ is the solution, and $u_x$, $u_{xx}$ and $u_t$ are recorded with it. No second time derivative and no mixed derivative is required.

**Nondegenerate case.** Suppose $a < b$ and $T > 0$. Then conditions 1–3 say exactly that $u$ lies in $C^2_1(Q)$, twice continuously differentiable in space and once in time, up to the boundary: the recorded functions are the derivatives of $u$ in the open rectangle, because derivatives are unique there, and continuity fixes them on $Q$. Changing $u$, $u_x$, $u_{xx}$ or $u_t$ outside $Q$ gives another inhabitant of the structure with the same traces on $Q$ (the structure is a bundle of functions on $\mathbb{R}^2$, not a quotient by agreement on $Q$).

**Degenerate cases.** The Lean structure has no hypothesis $a < b$ or $T > 0$. Outside $a < b$ and $T > 0$ it is only the literal bundle of conditions 1–4, and this note makes no claim that its derivative fields are derivatives of $u$ there. If $a \ge b$, the interval $(a, b)$ is empty, so conditions 2 and 4 are vacuous and nothing ties $u_x$ and $u_{xx}$ to $u$: for $a = b = 0$, $T = 1$, $f = 0$, the functions $u = 0$, $u_x = 7$, $u_{xx} = 11$, $u_t = 0$ satisfy 1–4, although $7$ and $11$ are not derivatives of $u$. If $T \le 0$, the interval $(0, T)$ is empty, so conditions 3 and 4 are vacuous and nothing ties $u_t$ to $u$ by the time-derivative condition; but condition 2 still applies (for $a < b$ and $T = 0$ it still forces $u_x$ and $u_{xx}$ at $t = 0$), and continuity of all four functions on $Q$ is still required when $Q$ is nonempty. If $a = b$ and $T > 0$, condition 3 still forces $u_t$ to be the time derivative of $u(\cdot, a)$ on $(0, T)$, while $u_x$ and $u_{xx}$ are unconstrained witnesses apart from continuity on $Q$. If $b < a$ or $T < 0$, the rectangle $Q$ is empty and condition 1 is vacuous too. The uniqueness theorems that use the structure assume $a < b$ and $T > 0$ (the torus ones fix $a = 0$, $b = 1$).

**Time convention.** The equation 4 is imposed only for $0 < t < T$, whereas Evans imposes it on $U_T = U \times (0, T]$, which includes $t = T$. The two agree when $f$ is continuous on $Q$ (and for $a < b$, $T > 0$), because continuity of $u_t$, $u_{xx}$ then carries the equation to $t = T$. For arbitrary $f$ they differ: with $a = 0$, $b = T = 1$, $u = u_x = u_{xx} = u_t = 0$ and $f(1, \cdot) = 1$, conditions 1–4 hold but Evans's equation fails at $t = T$. So the structure should be read as Evans's class $C^2_1$ with the equation on the open time interval, not as his full forced boundary-value problem.

## Why it matters

This is the class of solutions in the energy uniqueness theorem for the heat equation on an interval ([[Heat-Energy-Uniqueness-Interval]]) and in backwards uniqueness ([[Heat-Backwards-Uniqueness-Interval]]).

## Proof idea

This is a definition. Every function that is jointly twice continuously differentiable on a nondegenerate rectangle $Q$ has such derivative witnesses, with $f = u_t - u_{xx}$ (`exists_classicalSolution`), but the class is larger: $u(t, x) = |t - 1/2|^{3/2}$ on $[0, 1] \times [0, 1]$, with $f = u_t$, belongs to it and has no second time derivative at $t = 1/2$.

## Fidelity

Evans, *Partial Differential Equations*, 2nd ed. (2010), §2.3.4, printed p. 63, takes solutions in $C^2_1(\overline{U}_T)$, twice continuously differentiable in space and once in time up to the boundary, on a bounded open set $U \subseteq \mathbb{R}^n$. Here $n = 1$ and $U = (a, b)$, and, for $a < b$ and $T > 0$ (Evans's standing assumptions, which the Lean structure does not impose; see the degenerate cases in the Statement), the regularity is exactly Evans's: $u$, $u_x$, $u_{xx}$ and $u_t$ are continuous on the closed rectangle $\overline{U}_T = [0, T] \times [a, b]$. Until 1 December 2026 the structure also required $u$ to be jointly $C^2$ there, which is stronger; Codex's audit gave the counterexample above, and the owner decided on 1 December 2026 to remove the restriction (logged in `docs/SPEC_CHANGES.md`). Evans's backwards uniqueness theorem (Theorem 11, printed p. 64) assumes $C^2(\overline{U}_T)$; the interval and torus results that use this class need only $C^2_1$. The derivative identities are required at interior points of each coordinate slice, and continuity extends them to the closed rectangle. No energy identity or integrability is assumed. The structure was moved unchanged from `PDEBase.Parabolic.EnergyUniqueness` to `PDEBase.Spec.Parabolic.EnergyUniqueness` on 23 November 2026.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution`, in `PDEBase.Spec.Parabolic.EnergyUniqueness`

```lean
PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution (a b T : ℝ) (f : ℝ → ℝ → ℝ) : Type
```

## Lean dependencies

None with notes.
<!-- generated:end -->
