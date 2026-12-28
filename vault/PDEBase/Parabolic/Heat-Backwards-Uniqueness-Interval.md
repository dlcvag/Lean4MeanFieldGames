---
type: "theorem"
title: "Backwards uniqueness for the heat equation on an interval"
summary: "Two classical solutions of the homogeneous one-dimensional heat equation on a bounded interval with the same terminal and lateral Dirichlet values coincide at all earlier times."
tags: ["pde", "parabolic", "heat-equation", "energy-methods"]
aliases: []
lean: ["PDEBase.Parabolic.EnergyUniqueness.backwards_uniqueness"]
challenge: "Challenges.PDEBase.Parabolic.EnergyUniqueness"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "claude", "codex"]
---

## Statement

Let $a, b, T \in \mathbb{R}$ satisfy $a < b$ and $0 < T$. Suppose $u, v : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ are continuous on $[0, T] \times [a, b]$ and admit functions $u_x, u_{xx}, u_t$ and $v_x, v_{xx}, v_t$, continuous on $[0, T] \times [a, b]$, such that $\partial_x u(t, x) = u_x(t, x)$, $\partial_x u_x(t, x) = u_{xx}(t, x)$, $\partial_x v(t, x) = v_x(t, x)$ and $\partial_x v_x(t, x) = v_{xx}(t, x)$ for all $t \in [0, T]$ and $x \in (a, b)$, while $\partial_t u(t, x) = u_t(t, x)$ and $\partial_t v(t, x) = v_t(t, x)$ for all $t \in (0, T)$ and $x \in [a, b]$. Assume that for every $t \in (0, T)$ and $x \in (a, b)$,
$$
u_t(t, x) - u_{xx}(t, x) = 0 \qquad \text{and} \qquad v_t(t, x) - v_{xx}(t, x) = 0.
$$
Assume further that $u(T, x) = v(T, x)$ for all $x \in [a, b]$, and that $u(t, a) = v(t, a)$ and $u(t, b) = v(t, b)$ for all $t \in [0, T]$. Then
$$
u(t, x) = v(t, x)
$$
for every $t \in [0, T]$ and every $x \in [a, b]$.

In Lean, each solution with its derivatives is a [[Heat-Classical-Solution-Interval|classical solution of the heat equation on the interval]].

## Why it matters

Although the heat equation is smoothing and generally ill-posed backwards in time, a solution on a bounded interval is still uniquely determined by its terminal profile and lateral boundary data. Together with [[Heat-Energy-Uniqueness-Interval]], this shows that the heat semigroup is injective on classical solutions with prescribed Dirichlet data.

## Proof idea

Set $w = u - v$, a homogeneous solution vanishing on the terminal face $t = T$ and lateral boundary $x \in \{a, b\}$. Consider the reflected-time pairing
$$
p(s) = \int_a^b w(s, x) w(T - s, x)\,dx \qquad (s \in [0, T]).
$$
Differentiating under the integral sign on $(0, T)$, substituting $w_t = w_{xx}$, and integrating by parts in space yields two identical terms of opposite sign, so $p'(s) = 0$. Hence $p(T/2) = p(0) = 0$ because $w(T, \cdot) = 0$. Since $p(T/2) = \int_a^b w(T/2, x)^2\,dx$, continuity forces $w(T/2, \cdot) = 0$ on $[a, b]$. Iterating this halving step on $[0, T/2^n]$ gives $w(T/2^n, \cdot) = 0$ for every $n \in \mathbb{N}$; letting $n \to \infty$ by continuity gives $w(0, \cdot) = 0$, and forward energy uniqueness yields $w \equiv 0$ on $[0, T] \times [a, b]$.

## Fidelity

Source: Evans, *Partial Differential Equations*, second edition, §2.3.4, Theorem 11, printed pp. 64–65.

Differences from the source:
- Evans treats a bounded open set $U \subset \mathbb{R}^n$ with $C^1$ boundary ($\partial U$ is $C^1$ in Evans's statement); Lean restricts to a one-dimensional bounded open interval $(a, b) \subset \mathbb{R}$.
- Evans Theorem 11 (p. 64) assumes $u, \tilde u \in C^2(\overline{U}_T)$, jointly $C^2$ up to the boundary. The Lean requires only that $u, v$ lie in `PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution a b T (fun _ _ => 0)`, Evans's class $C^2_1$ up to the boundary: $u$, $u_x$, $u_{xx}$ and $u_t$ continuous on $[0, T] \times [a, b]$. This class is larger, so the Lean statement is a generalization of the source's in this respect: its proof never differentiates twice in time. (Until 1 December 2026 the class required joint $C^2$, matching Evans exactly; the owner changed it to $C^2_1$ to match Theorem 10.)
- Evans states $u(\cdot, T) = v(\cdot, T)$ on $U$ and concludes $u \equiv v$ in $U_T$; Lean states terminal equality on $[a, b]$ and concludes equality on the closed cylinder $[0, T] \times [a, b]$ (equivalent by continuity up to the boundary).
- The proof replaces Evans's logarithmic convexity argument with conservation of the reflected-time pairing, iterated halving, and forward uniqueness, without changing the statement or assuming any energy estimate.
- `ClassicalSolution` is defined in `lean/PDEBase/Spec/Parabolic/EnergyUniqueness.lean`, with the definition note [[Heat-Classical-Solution-Interval]]. This note's target is in its `challenge` module, and the statement above spells out the fields of `ClassicalSolution` inline.

Vacuity check:
- Non-vacuity is witnessed by `zeroSolution a b T` and by nontrivial homogeneous Fourier modes such as $e^{-(\pi/(b-a))^2 t}\sin(\pi(x-a)/(b-a))$.
- Derivatives in `ClassicalSolution` use `HasDerivAt` rather than `fderiv`, avoiding default-zero derivative traps; the statement contains no integrals or division.
- Equating terminal and lateral traces of two given solutions $u, v$ is always satisfied when $u = v$, so no hypothesis is unsatisfiable.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Parabolic.EnergyUniqueness`

**Lean:** `PDEBase.Parabolic.EnergyUniqueness.backwards_uniqueness`, in `PDEBase.Parabolic.EnergyUniqueness`

```lean
PDEBase.Parabolic.EnergyUniqueness.backwards_uniqueness {a b T : ℝ} (hab : a < b) (hT : 0 < T)
  (u v : PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution a b T fun x x_1 => 0)
  (hterminal : ∀ x ∈ Set.Icc a b, u.value T x = v.value T x)
  (hboundary : ∀ t ∈ Set.Icc 0 T, u.value t a = v.value t a ∧ u.value t b = v.value t b) (t : ℝ) :
  t ∈ Set.Icc 0 T → ∀ x ∈ Set.Icc a b, u.value t x = v.value t x
```

**Proof record:** [[Heat-Backwards-Uniqueness-Interval.proof]]

## Lean dependencies

- [[Heat-Classical-Solution-Interval]]
<!-- generated:end -->
