---
type: "theorem"
title: "Energy uniqueness for the heat equation on the unit torus"
summary: "Two spatially 1-periodic classical solutions of the one-dimensional heat equation with the same forcing and initial values coincide for all times and all real spatial representatives."
tags: ["pde", "parabolic", "heat-equation", "energy-methods", "torus", "project-lemma"]
aliases: []
lean: ["PDEBase.Parabolic.EnergyUniquenessTorus.uniqueness"]
challenge: "Challenges.PDEBase.Parabolic.EnergyUniquenessTorus"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "claude", "codex"]
---

## Statement

Let $T \in \mathbb{R}$ satisfy $0 < T$, and let $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. Suppose $u, v : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ are continuous on $[0, T] \times [0, 1]$ and admit functions $u_x, u_{xx}, u_t$ and $v_x, v_{xx}, v_t$, continuous on $[0, T] \times [0, 1]$, such that $\partial_x u(t, x) = u_x(t, x)$, $\partial_x u_x(t, x) = u_{xx}(t, x)$, $\partial_x v(t, x) = v_x(t, x)$ and $\partial_x v_x(t, x) = v_{xx}(t, x)$ for all $t \in [0, T]$ and $x \in (0, 1)$, while $\partial_t u(t, x) = u_t(t, x)$ and $\partial_t v(t, x) = v_t(t, x)$ for all $t \in (0, T)$ and $x \in [0, 1]$. Assume that for every $t \in (0, T)$ and $x \in (0, 1)$,
$$
u_t(t, x) - u_{xx}(t, x) = f(t, x) \qquad \text{and} \qquad v_t(t, x) - v_{xx}(t, x) = f(t, x).
$$
Assume further that for every $t \in [0, T]$, the functions $x \mapsto u(t, x)$, $x \mapsto u_x(t, x)$, $x \mapsto v(t, x)$ and $x \mapsto v_x(t, x)$ are $1$-periodic on $\mathbb{R}$, and that $u(0, x) = v(0, x)$ for all $x \in [0, 1]$. Then
$$
u(t, x) = v(t, x)
$$
for every $t \in [0, T]$ and every $x \in \mathbb{R}$.

In Lean, each solution with its derivatives is a [[Heat-Classical-Solution-Interval|classical solution of the heat equation]] on the period cell.

## Why it matters

Mean-field games and periodic parabolic problems are routinely posed on the torus, where boundary terms disappear by periodicity rather than Dirichlet conditions. This gives forward uniqueness for classical periodic solutions on the one-dimensional unit torus and complements [[Heat-Energy-Uniqueness-Interval]] and [[Heat-Backwards-Uniqueness-Torus]].

## Proof idea

Set $w = u - v$, which solves the homogeneous heat equation on $(0, T) \times (0, 1)$ with $w(0, \cdot) = 0$ on $[0, 1]$. Because $u, v, u_x, v_x$ are $1$-periodic in space at each $t \in [0, T]$, we have $w(t, 1) = w(t, 0)$ and $w_x(t, 1) = w_x(t, 0)$, so the boundary flux $w(t, 1) w_x(t, 1) - w(t, 0) w_x(t, 0)$ vanishes. The interval energy monotonicity argument therefore forces $w(t, y) = 0$ for all $t \in [0, T]$ and $y \in [0, 1]$, and $1$-periodicity of $w(t, \cdot)$ transports equality from $[0, 1)$ to every $x \in \mathbb{R}$.

## Fidelity

Source: Periodic analogue of Evans, *Partial Differential Equations*, second edition, §2.3.4, Theorem 10, printed p. 63.

Differences from the source:
- Evans proves Theorem 10 on a bounded smooth domain $U \subset \mathbb{R}^n$ with Dirichlet boundary data; this is the one-dimensional unit-torus analogue, not a separate theorem printed in Evans. There is no lateral boundary datum.
- The unit torus $\mathbb{R}/\mathbb{Z}$ is represented by $1$-periodic lifts on $\mathbb{R}$, with `PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution 0 1 T f` checking Evans's $C^2_1$ regularity ($u$, $u_x$, $u_{xx}$, $u_t$ continuous) and the PDE on the period cell $[0, T] \times [0, 1]$. This covers smooth periodic solutions in particular, and no higher-dimensional torus claim is made.
- Note that `ClassicalSolution 0 1 T f` only ties `dx` to the spatial derivative on $(0, 1)$ (and by continuity to the one-sided derivatives at $0$ and $1$), whereas `Function.Periodic (u.dx t) 1` is stated on all of $\mathbb{R}$; any $1$-periodic lift in this class satisfies this by taking its actual spatial derivative everywhere on $\mathbb{R}$.
- `ClassicalSolution` is defined in `lean/PDEBase/Spec/Parabolic/EnergyUniqueness.lean`, with the definition note [[Heat-Classical-Solution-Interval]]. This note's target is in its `challenge` module, and the statement above spells out the fields of `ClassicalSolution` inline.

Vacuity check:
- Non-vacuity is witnessed by `zeroSolution 0 1 T` (which is $1$-periodic in both `value` and `dx`) and by smooth $1$-periodic solutions such as $e^{-4\pi^2 t}\cos(2\pi x)$ for $f = 0$.
- Derivatives in `ClassicalSolution` use `HasDerivAt` rather than `fderiv`, avoiding default-zero derivative traps; the statement contains no integrals or division.
- Periodicity and initial equality on $[0, 1]$ are trivially satisfied whenever $u = v$ is any $1$-periodic classical solution, so no hypothesis is unsatisfiable.

No source prints this result: it is an unprinted periodic analogue of Evans's Theorem 10, and a project lemma. Evans is background only.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Parabolic.EnergyUniquenessTorus`

**Lean:** `PDEBase.Parabolic.EnergyUniquenessTorus.uniqueness`, in `PDEBase.Parabolic.EnergyUniquenessTorus`

```lean
PDEBase.Parabolic.EnergyUniquenessTorus.uniqueness {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ → ℝ}
  (u v : PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution 0 1 T f)
  (hu : ∀ t ∈ Set.Icc 0 T, Function.Periodic (u.value t) 1 ∧ Function.Periodic (u.dx t) 1)
  (hv : ∀ t ∈ Set.Icc 0 T, Function.Periodic (v.value t) 1 ∧ Function.Periodic (v.dx t) 1)
  (hinitial : ∀ x ∈ Set.Icc 0 1, u.value 0 x = v.value 0 x) (t : ℝ) :
  t ∈ Set.Icc 0 T → ∀ (x : ℝ), u.value t x = v.value t x
```

**Proof record:** [[Heat-Energy-Uniqueness-Torus.proof]]

## Lean dependencies

- [[Heat-Classical-Solution-Interval]]
<!-- generated:end -->
