---
type: "theorem"
title: "Energy uniqueness for the heat equation on an interval"
summary: "Two classical solutions of the one-dimensional heat equation on a bounded interval with the same forcing, initial values and lateral Dirichlet values coincide on the closed cylinder."
tags: ["pde", "parabolic", "heat-equation", "energy-methods"]
aliases: []
lean: ["PDEBase.Parabolic.EnergyUniqueness.uniqueness"]
challenge: "Challenges.PDEBase.Parabolic.EnergyUniqueness"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "claude", "codex"]
---

## Statement

Let $a, b, T \in \mathbb{R}$ satisfy $a < b$ and $0 < T$, and let $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. Suppose $u, v : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ are continuous on $[0, T] \times [a, b]$ and admit functions $u_x, u_{xx}, u_t$ and $v_x, v_{xx}, v_t$, continuous on $[0, T] \times [a, b]$, such that $\partial_x u(t, x) = u_x(t, x)$, $\partial_x u_x(t, x) = u_{xx}(t, x)$, $\partial_x v(t, x) = v_x(t, x)$ and $\partial_x v_x(t, x) = v_{xx}(t, x)$ for all $t \in [0, T]$ and $x \in (a, b)$, while $\partial_t u(t, x) = u_t(t, x)$ and $\partial_t v(t, x) = v_t(t, x)$ for all $t \in (0, T)$ and $x \in [a, b]$. Assume that for every $t \in (0, T)$ and $x \in (a, b)$,
$$
u_t(t, x) - u_{xx}(t, x) = f(t, x) \qquad \text{and} \qquad v_t(t, x) - v_{xx}(t, x) = f(t, x).
$$
Assume further that $u(0, x) = v(0, x)$ for all $x \in [a, b]$, and that $u(t, a) = v(t, a)$ and $u(t, b) = v(t, b)$ for all $t \in [0, T]$. Then
$$
u(t, x) = v(t, x)
$$
for every $t \in [0, T]$ and every $x \in [a, b]$.

In Lean, each solution with its derivatives is a [[Heat-Classical-Solution-Interval|classical solution of the heat equation on the interval]].

## Why it matters

This is the model energy-method uniqueness theorem for the initial-boundary value problem of the heat equation. Together with [[Heat-Backwards-Uniqueness-Interval]], it provides the basic uniqueness theory on bounded intervals and supplies the forward-uniqueness step used in the backwards-uniqueness proof.

## Proof idea

Set $w = u - v$, which solves the homogeneous equation $w_t - w_{xx} = 0$ on $(0, T) \times (a, b)$ with zero initial and lateral boundary values. Differentiate the energy $e(t) = \int_a^b w(t, x)^2\,dx$ under the integral sign for $t \in (0, T)$, use $w_t = w_{xx}$ (extended to $[a, b]$ by continuity), and integrate by parts in $x$; the boundary terms vanish because $w(t, a) = w(t, b) = 0$, giving $e'(t) = -2 \int_a^b w_x(t, x)^2\,dx \le 0$. Thus $e$ is nonincreasing on $[0, T]$. Since $e(0) = 0$ and $e(t) \ge 0$, we have $e(t) = 0$ for all $t \in [0, T]$, and continuity of $w(t, \cdot)$ forces $w(t, x) = 0$ on $[0, T] \times [a, b]$.

## Fidelity

Source: Evans, *Partial Differential Equations*, second edition, §2.3.4, Theorem 10, printed p. 63.

Differences from the source:
- Evans states uniqueness on a bounded open set $U \subset \mathbb{R}^n$ with smooth boundary; Lean restricts to a one-dimensional bounded open interval $(a, b) \subset \mathbb{R}$.
- Evans assumes $u \in C^2_1(\overline{U}_T)$: $u$, $Du$, $D^2u$ and $u_t$ continuous up to the boundary (printed p. 63). Lean packages solutions in `PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution`, which asks for exactly this in one space dimension: $u$, $u_x$, $u_{xx}$ and $u_t$ continuous on $[0, T] \times [a, b]$, with no second time derivative and no mixed derivative. So there is no regularity difference from the source. (Until 1 December 2026 the class also required joint $C^2$; the owner removed that restriction.)
- Rather than naming a single boundary datum $g$ on the parabolic boundary $\Gamma_T$ and asserting at most one solution, Lean takes two solutions $u, v$ with the same forcing $f$ and equal initial and lateral traces and concludes $u = v$ on $[0, T] \times [a, b]$. Like Evans's theorem, this asserts uniqueness only, not existence.
- `ClassicalSolution` is defined in `lean/PDEBase/Spec/Parabolic/EnergyUniqueness.lean`, with the definition note [[Heat-Classical-Solution-Interval]]. This note's target is in its `challenge` module, and the statement above spells out the fields of `ClassicalSolution` inline.

Vacuity check:
- Non-vacuity is witnessed by `zeroSolution a b T` (for $f = 0$) and by `exists_classicalSolution`, which constructs a `ClassicalSolution` from any jointly $C^2$ function on $[0, T] \times [a, b]$ with its induced forcing; nontrivial homogeneous solutions such as $e^{-(\pi/(b-a))^2 t}\sin(\pi(x-a)/(b-a))$ also inhabit the class.
- Derivatives in `ClassicalSolution` are witnessed via `HasDerivAt` rather than `fderiv`, so no default-zero derivative trap occurs; the statement contains no integrals or division.
- Because the hypotheses equate traces of two given solutions (satisfied whenever $u = v$), there is no unsatisfiable compatibility condition on boundary data.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Parabolic.EnergyUniqueness`

**Lean:** `PDEBase.Parabolic.EnergyUniqueness.uniqueness`, in `PDEBase.Parabolic.EnergyUniqueness`

```lean
PDEBase.Parabolic.EnergyUniqueness.uniqueness {a b T : ℝ} (hab : a < b) (hT : 0 < T) {f : ℝ → ℝ → ℝ}
  (u v : PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution a b T f)
  (hinitial : ∀ x ∈ Set.Icc a b, u.value 0 x = v.value 0 x)
  (hboundary : ∀ t ∈ Set.Icc 0 T, u.value t a = v.value t a ∧ u.value t b = v.value t b) (t : ℝ) :
  t ∈ Set.Icc 0 T → ∀ x ∈ Set.Icc a b, u.value t x = v.value t x
```

**Proof record:** [[Heat-Energy-Uniqueness-Interval.proof]]

## Lean dependencies

- [[Heat-Classical-Solution-Interval]]
<!-- generated:end -->
