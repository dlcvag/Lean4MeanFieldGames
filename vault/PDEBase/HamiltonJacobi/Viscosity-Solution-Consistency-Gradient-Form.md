---
type: "theorem"
title: "A viscosity solution of $u_t + H(x, Du) = 0$ satisfies the equation where it is differentiable"
summary: "A continuous viscosity solution of u_t + H(x, Du) = 0 on (0, ∞) × ℝⁿ, with H a function of the position and the gradient, satisfies u_t(t₀, x₀) + H(x₀, Du(t₀, x₀)) = 0 at every point with t₀ > 0 where it is differentiable."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: ["Theorem 1.16 of Tran"]
lean: ["PDEBase.HamiltonJacobi.tran_theorem_1_16"]
challenge: "Challenges.PDEBase.HamiltonJacobi.CauchyConsistency"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: ""
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, and let $u : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ be continuous on $(0, \infty) \times \mathbb{R}^n$ and a [[Viscosity-Solution]] of
$$
u_t + H(x, Du) = 0 \qquad \text{in } (0, \infty) \times \mathbb{R}^n ,
$$
where the Hamiltonian of the predicate, a function of $t$, $x$ and a linear functional $q$ on $\mathbb{R}^n$, is $H(x, p)$ with $p$ the vector that represents $q$. If $u$ is differentiable at $(t_0, x_0)$ with $t_0 > 0$, then
$$
u_t(t_0, x_0) + H\bigl(x_0, Du(t_0, x_0)\bigr) = 0,
$$
where $u_t(t_0, x_0)$ is the derivative of $s \mapsto u(s, x_0)$ at $t_0$ and $Du(t_0, x_0)$ is the gradient of $y \mapsto u(t_0, y)$ at $x_0$.

## Why it matters

It is the consistency of the notion of viscosity solution in the form of Chapter 1 of the book: wherever a viscosity solution is differentiable it is a classical solution there. Together with Rademacher's theorem it shows that a Lipschitz viscosity solution solves the equation almost everywhere.

## Proof idea

It is the library's [[Viscosity-Solution-Consistency]], the case of the time interval $(0, \infty)$ and a Hamiltonian $(t, x, q) \mapsto H(x, p_q)$, with $p_q$ the gradient that represents $q$; the gradient of $y \mapsto u(t_0, y)$ is by definition the vector that represents its derivative. The library's proof is the book's: by Lemma 1.15 ([[Touching-By-C1-Function]]) there are $C^1$ functions touching $u$ from above and below at $(t_0, x_0)$ with the derivative of $u$ there, and the two viscosity tests give the two inequalities.

## Fidelity

1. Tran (2021), Theorem 1.16, `chapter1-HJ.tex`, lines 755–761; proof lines 763–770.
2. Differences from the book:
   - **Every viscosity solution, not only the one "constructed by the vanishing viscosity method".** The book's proof uses only the viscosity tests and Lemma 1.15, so the statement holds for every continuous viscosity solution, as the inventory notes.
   - The book's solution is a function of $(x, t)$ in $\mathrm{BUC}$; here it is a function of $(t, x)$, time first as in the library, and only continuity on the open set $(0, \infty) \times \mathbb{R}^n$ is assumed.
   - The definition of viscosity solution is the library's (local extrema against $C^1$ test functions), equivalent to Tran's Definition 1.5 with strict extrema by [[Viscosity-Strict-Test-Equivalence]].
   - No regularity of $H$ is needed.
3. Vacuity check: classical solutions, for example $u(t, x) = -t\,H(0)$ for $H$ independent of $x$, are viscosity solutions ([[Classical-Solution-Is-Viscosity-Solution]]) and differentiable everywhere. The derivatives in the conclusion are genuine, since differentiability of $u$ at $(t_0, x_0)$ gives differentiability of both partial maps.
4. Misprints: row 3 of `paper_registry/misprints/Tran2021.md`, the book's $H(x, Du(x_0, t_0))$, read as $H(x_0, Du(x_0, t_0))$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.CauchyConsistency`

**Lean:** `PDEBase.HamiltonJacobi.tran_theorem_1_16`, in `PDEBase.HamiltonJacobi.CauchyConsistency`

```lean
PDEBase.HamiltonJacobi.tran_theorem_1_16 {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u (Set.Ioi 0 ×ˢ Set.univ))
  (hu :
    PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
      (fun x x_1 q => H x_1 ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) u)
  {t₀ : ℝ} (ht₀ : 0 < t₀) {x₀ : EuclideanSpace ℝ (Fin n)} (hdu : DifferentiableAt ℝ u (t₀, x₀)) :
  deriv (fun s => u (s, x₀)) t₀ + H x₀ (gradient (fun y => u (t₀, y)) x₀) = 0
```

**Proof record:** [[Viscosity-Solution-Consistency-Gradient-Form.proof]]

## Lean dependencies

- [[Viscosity-Solution]]
<!-- generated:end -->
