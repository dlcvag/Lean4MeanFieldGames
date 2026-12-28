---
type: "theorem"
title: "Backwards uniqueness for the heat equation on the unit torus"
summary: "Two spatially 1-periodic classical solutions of the homogeneous one-dimensional heat equation with the same terminal values coincide at all earlier times and all real spatial representatives."
tags: ["pde", "parabolic", "heat-equation", "energy-methods", "torus", "project-lemma"]
aliases: []
lean: ["PDEBase.Parabolic.EnergyUniquenessTorus.backwards_uniqueness"]
challenge: "Challenges.PDEBase.Parabolic.EnergyUniquenessTorus"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "claude", "codex"]
---

## Statement

Let $T \in \mathbb{R}$ satisfy $0 < T$. Suppose $u, v : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ are continuous on $[0, T] \times [0, 1]$ and admit functions $u_x, u_{xx}, u_t$ and $v_x, v_{xx}, v_t$, continuous on $[0, T] \times [0, 1]$, such that $\partial_x u(t, x) = u_x(t, x)$, $\partial_x u_x(t, x) = u_{xx}(t, x)$, $\partial_x v(t, x) = v_x(t, x)$ and $\partial_x v_x(t, x) = v_{xx}(t, x)$ for all $t \in [0, T]$ and $x \in (0, 1)$, while $\partial_t u(t, x) = u_t(t, x)$ and $\partial_t v(t, x) = v_t(t, x)$ for all $t \in (0, T)$ and $x \in [0, 1]$. Assume that for every $t \in (0, T)$ and $x \in (0, 1)$,
$$
u_t(t, x) - u_{xx}(t, x) = 0 \qquad \text{and} \qquad v_t(t, x) - v_{xx}(t, x) = 0.
$$
Assume further that for every $t \in [0, T]$, the functions $x \mapsto u(t, x)$, $x \mapsto u_x(t, x)$, $x \mapsto v(t, x)$ and $x \mapsto v_x(t, x)$ are $1$-periodic on $\mathbb{R}$, and that $u(T, x) = v(T, x)$ for all $x \in [0, 1]$. Then
$$
u(t, x) = v(t, x)
$$
for every $t \in [0, T]$ and every $x \in \mathbb{R}$.

In Lean, each solution with its derivatives is a [[Heat-Classical-Solution-Interval|classical solution of the heat equation]] on the period cell.

## Why it matters

This establishes injectivity of the periodic one-dimensional heat flow on classical solutions without lateral boundary conditions, complementing [[Heat-Backwards-Uniqueness-Interval]] and [[Heat-Energy-Uniqueness-Torus]].

## Proof idea

Set $w = u - v$, a homogeneous solution on $(0, T) \times (0, 1)$ with $w(T, \cdot) = 0$ on $[0, 1]$. For any $s, r \in [0, T]$, $1$-periodicity of $u, v$ and $u_x, v_x$ gives $w(s, 1) = w(s, 0)$ and $w_x(r, 1) = w_x(r, 0)$, so the bilinear boundary term $w(s, 1) w_x(r, 1) - w(s, 0) w_x(r, 0)$ vanishes. The reflected-time pairing and iterated-halving argument on $[0, 1]$ therefore forces $w(t, y) = 0$ for all $t \in [0, T]$ and $y \in [0, 1]$, and $1$-periodicity of $w(t, \cdot)$ extends equality to every $x \in \mathbb{R}$.

## Fidelity

Source: Periodic analogue of Evans, *Partial Differential Equations*, second edition, §2.3.4, Theorem 11, printed pp. 64–65.

Differences from the source:
- Evans proves Theorem 11 on a bounded smooth domain $U \subset \mathbb{R}^n$ with Dirichlet boundary data; this is the one-dimensional unit-torus analogue, not a separate theorem printed in Evans.
- The unit torus $\mathbb{R}/\mathbb{Z}$ is represented by $1$-periodic lifts on $\mathbb{R}$, with `PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution 0 1 T (fun _ _ => 0)` requiring Evans's $C^2_1$ regularity on $[0, T] \times [0, 1]$: $u$, $u_x$, $u_{xx}$ and $u_t$ continuous. This is larger than the $C^2$ class of Evans's Theorem 11 (printed p. 64, $C^2$ on the closed cylinder), and covers smooth periodic solutions in particular.
- The proof uses conservation of the reflected-time pairing, iterated halving, and forward uniqueness rather than Evans's logarithmic convexity argument.
- As in [[Heat-Energy-Uniqueness-Torus]], `ClassicalSolution` relates `dx` to the spatial derivative on $(0, 1)$ (and by continuity at $0$ and $1$), while `Function.Periodic (u.dx t) 1` is stated on all of $\mathbb{R}$; any $1$-periodic lift in this class satisfies this via its spatial derivative on $\mathbb{R}$.
- `ClassicalSolution` is defined in `lean/PDEBase/Spec/Parabolic/EnergyUniqueness.lean`, with the definition note [[Heat-Classical-Solution-Interval]]. This note's target is in its `challenge` module, and the statement above spells out the fields of `ClassicalSolution` inline.

Vacuity check:
- Non-vacuity is witnessed by `zeroSolution 0 1 T` and by nontrivial smooth $1$-periodic homogeneous solutions such as $e^{-4\pi^2 t}\cos(2\pi x)$.
- Derivatives in `ClassicalSolution` use `HasDerivAt` rather than `fderiv`, avoiding default-zero derivative traps; the statement contains no integrals or division.
- Periodicity and terminal equality on $[0, 1]$ are satisfied whenever $u = v$ is any $1$-periodic homogeneous classical solution, so no hypothesis is unsatisfiable.

No source prints this result: it is an unprinted periodic analogue of Evans's Theorem 11, and a project lemma. Evans is background only.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Parabolic.EnergyUniquenessTorus`

**Lean:** `PDEBase.Parabolic.EnergyUniquenessTorus.backwards_uniqueness`, in `PDEBase.Parabolic.EnergyUniquenessTorus`

```lean
PDEBase.Parabolic.EnergyUniquenessTorus.backwards_uniqueness {T : ℝ} (hT : 0 < T)
  (u v : PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution 0 1 T fun x x_1 => 0)
  (hu : ∀ t ∈ Set.Icc 0 T, Function.Periodic (u.value t) 1 ∧ Function.Periodic (u.dx t) 1)
  (hv : ∀ t ∈ Set.Icc 0 T, Function.Periodic (v.value t) 1 ∧ Function.Periodic (v.dx t) 1)
  (hterminal : ∀ x ∈ Set.Icc 0 1, u.value T x = v.value T x) (t : ℝ) :
  t ∈ Set.Icc 0 T → ∀ (x : ℝ), u.value t x = v.value t x
```

**Proof record:** [[Heat-Backwards-Uniqueness-Torus.proof]]

## Lean dependencies

- [[Heat-Classical-Solution-Interval]]
<!-- generated:end -->
