---
type: "theorem"
title: "Uniqueness of correctors for |p| - V in dimension one when |p| is at least the mean of V"
summary: "For V continuous, 1-periodic and nonnegative and |p| at least the mean of V, every Lipschitz periodic solution of |p + v'| - V = |p| - mean of V is C1 with v' = +-(V - mean of V), so solutions are unique up to constants, and the primitive of +-(V - mean of V) is one."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.cell_1d_deriv_eq_of_ge_mean", "PDEBase.HamiltonJacobi.cell_1d_unique_up_to_const_of_ge_mean", "PDEBase.HamiltonJacobi.cell_1d_primitive_isSolution_of_ge_mean"]
challenge: "Challenges.PDEBase.HamiltonJacobi.CorrectorExamples"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $V : \mathbb{R} \to \mathbb{R}$ be continuous, $1$-periodic and nonnegative, $\langle V \rangle = \int_0^1 V$, and $p \in \mathbb{R}$ with $\lvert p \rvert \ge \langle V \rangle$. Consider the equation
$$
\lvert p + v'(y) \rvert - V(y) = \lvert p \rvert - \langle V \rangle \qquad \text{on } \mathbb{R},
$$
in the sense of [[Static-Viscosity-Solution]] on $\mathbb{R}^1$, functions of one variable being read through the coordinate. Let $s(y) = V(y) - \langle V \rangle$ if $p \ge 0$ and $s(y) = -(V(y) - \langle V \rangle)$ if $p < 0$.

1. Every Lipschitz, $1$-periodic viscosity solution $v$ is $C^1$, with $v'(y) = s(y)$ for every $y$.
2. Any two Lipschitz, $1$-periodic viscosity solutions differ by a constant.
3. The primitive $v_0(y) = \int_0^y s$ is $C^1$, $1$-periodic, satisfies the equation classically at every $y$, and is a viscosity solution.

## Why it matters

It completes Proposition 4.44: for $\lvert p \rvert \ge \langle V \rangle$, where $\overline{H}(p) = \lvert p \rvert - \langle V \rangle > 0$ or $= 0$ at the threshold ([[Effective-Hamiltonian-One-Dimension]]), the cell problem has a unique solution up to constants, in contrast with the non-uniqueness of [[Cell-Problem-Nonuniqueness-Examples]] on the flat part.

## Proof idea

As in the book, for $p \ge \langle V \rangle$ (the other sign is symmetric). A Lipschitz solution is differentiable almost everywhere and satisfies the equation there. Integrating over a period, $\lvert p \rvert = \int_0^1 \lvert p + v' \rvert \ge \lvert \int_0^1 (p + v') \rvert = \lvert p \rvert$, so equality holds and $p + v' \ge 0$ almost everywhere, hence $v' = V - \langle V \rangle$ almost everywhere. Then $v$ is the primitive of a continuous function plus a constant, so it is $C^1$ with that derivative everywhere. Part 2 follows, and part 3 is a direct computation, with periodicity from $\int_0^1 s = 0$.

## Fidelity

1. Tran (2021), the proposition after Example 4.43 (inventory item 4.44), `chapter-periodic.tex`, statement lines 2875–2891 (the "Moreover" sentence), proof lines 2894–2918.
2. Differences from the book:
   - The book's cell problem is $\lvert p + v' \rvert - V = \overline{H}(p)$, and $\overline{H}(p) = \lvert p \rvert - \langle V \rangle$ by its formula, which uses $\min V = 0$. The Lean writes the constant $\lvert p \rvert - \langle V \rangle$ explicitly, and needs only $V \ge 0$, not $\min V = 0$. With $\min V = 0$ the two equations are the same, by [[Effective-Hamiltonian-One-Dimension]].
   - The book's solutions are on the torus and Lipschitz by coercivity; the Lean asks for Lipschitz $1$-periodic functions on $\mathbb{R}$. Every continuous periodic solution is Lipschitz here (see [[Cell-Constant]]), so this is no restriction.
   - Part 1 states more than the book's conclusion (that $v' = V - \langle V \rangle$, so $v$ is unique up to constants): it gives $C^1$ regularity and the formula at every point, with the sign of $p$. Part 3 is implicit in the book.
3. Vacuity check: satisfiable ($V(y) = 1 - \cos(2\pi y)$, $p = 1$). `deriv` is applied to functions shown to be $C^1$ in the same statement, so it is a genuine derivative. The integrals are of continuous functions over bounded intervals. No division, infimum or supremum appears.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns this proposition.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.CorrectorExamples`

**Lean:** `PDEBase.HamiltonJacobi.cell_1d_deriv_eq_of_ge_mean`, in `PDEBase.HamiltonJacobi.CorrectorExamples.OneDimUniqueness`

```lean
PDEBase.HamiltonJacobi.cell_1d_deriv_eq_of_ge_mean {V : ℝ → ℝ} (hV_cont : Continuous V)
  (hV_per : Function.Periodic V 1) (hV_nn : ∀ (y : ℝ), 0 ≤ V y) {p : ℝ}
  (hp : ∫ (y : ℝ) in 0..1, V y ≤ |p|) {K : NNReal} {v : ℝ → ℝ} (hv_lip : LipschitzWith K v)
  (hv_per : Function.Periodic v 1)
  (hv_sol :
    PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ
      (fun y x q => |p + q.ofLp 0| - V (y.ofLp 0) - (|p| - ∫ (x : ℝ) in 0..1, V x)) fun y =>
      v (y.ofLp 0)) :
  ContDiff ℝ 1 v ∧
    ∀ (y : ℝ),
      deriv v y = if 0 ≤ p then V y - ∫ (x : ℝ) in 0..1, V x else -(V y - ∫ (x : ℝ) in 0..1, V x)
```

**Proof record:** [[Norm-Potential-Corrector-Uniqueness.proof]]

## Lean dependencies

- [[Static-Viscosity-Solution]]
<!-- generated:end -->
