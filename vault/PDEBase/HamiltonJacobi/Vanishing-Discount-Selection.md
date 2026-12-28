---
type: "theorem"
title: "Selection for the vanishing discount: the whole family of discounted solutions converges"
summary: "For a continuous, periodic, coercive Hamiltonian that is convex in p, the whole family v^λ + H̄(0)/λ of discounted solutions converges uniformly as λ → 0."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "vanishing-discount", "selection-problem"]
aliases: ["Theorem 6.9 of Tran"]
lean: ["PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_tendstoUniformly_discounted_add_effective"]
challenge: "Challenges.PDEBase.HamiltonJacobi.VanishingDiscountSelection"
task: "TRAN-THM-6-9"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian|periodic coercive Hamiltonian]] such that $p \mapsto H(y, p)$ is convex for every $y$. For $\lambda > 0$ let $v^\lambda = v^\lambda(\cdot, 0)$ be the [[Discounted-Cell-Solution|discounted cell solution]] at $p = 0$: the unique bounded continuous viscosity solution of
$$
\lambda v^\lambda + H(y, Dv^\lambda) = 0 \qquad \text{in } \mathbb{R}^n,
$$
which is periodic and Lipschitz. Let $\overline{H}(0)$ be the value at $0$ of the [[Effective-Hamiltonian]]. Then there is a continuous function $v^0 : \mathbb{R}^n \to \mathbb{R}$ such that
$$
v^\lambda + \lambda^{-1}\overline{H}(0) \longrightarrow v^0 \qquad \text{uniformly on } \mathbb{R}^n \text{ as } \lambda \to 0^+.
$$

## Why it matters

In general one only has convergence along subsequences, to solutions of the cell problem, which often has many solutions (Chapter 4). This theorem says that in the convex case the whole family converges, so the discount selects one solution of the cell problem. It is the first application of the duality method of Chapter 6, and Theorem 6.10 ([[Vanishing-Discount-Limit-Characterization]]) identifies the limit.

## Proof idea

Subtract a constant from $H$ so that $\overline{H}(0) = 0$, and reduce to $H(y, p) = \max_{\lvert v\rvert \le h}(p\cdot v - L(y, v))$ with $L$ continuous, which does not change $v^\lambda$ since $\lvert Dv^\lambda\rvert$ is bounded. Then $\lVert v^\lambda\rVert_\infty + \lVert Dv^\lambda\rVert_\infty \le C$, so the set $\mathcal{U}$ of accumulation points as $\lambda \to 0$ is nonempty, and it suffices to show $u(z) \ge w(z)$ for $u, w \in \mathcal{U}$. Take $v^{\lambda_j} \to u$ and $v^{\delta_j} \to w$. By the duality formula (Theorem 6.3) there are probability measures $\mu_j \in \mathcal{G}_{z,\lambda_j}'$ with $\lambda_j v^{\lambda_j}(z) = \int L\,d\mu_j$. A subsequence converges weakly to $\mu$, which lies in $\mathcal{G}_0'$ by [[Evaluation-Cone-Weak-Limit]] with $\int L\,d\mu = 0$. Testing the cones with $(L - \delta_j v^{\delta_j}, v^{\delta_j}) \in \mathcal{F}_0$ and $(L + \lambda_j w, w) \in \mathcal{F}_{\lambda_j}$ gives $\langle\mu, w\rangle \le 0$ and $u(z) - w(z) + \langle\mu, w\rangle \ge 0$, hence $u(z) \ge w(z)$.

## Fidelity

1. Tran (2021), Theorem 6.9 (`thm: selection problem vanishing discount`), `chapter-convextorus.tex`, statement lines 465–469, proof lines 471–514; the assumption `condition H convex in torus` at lines 17–23 and the problem `eq: v lam` at lines 28–31.
2. Differences from the book:
   - **The torus is its lift.** Functions on $\mathbb{T}^n$ are $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$. $v^\lambda$ is the unique bounded continuous viscosity solution on $\mathbb{R}^n$, which is periodic and Lipschitz, so it is the book's unique Lipschitz solution on the torus. "Convergent in $C(\mathbb{T}^n)$" is uniform convergence on $\mathbb{R}^n$ of the lifts, to a continuous function.
   - **The limit is a continuous function.** The book says the family is convergent in $C(\mathbb{T}^n)$; the Lean asks for a continuous limit $v^0$, and uniform convergence is as $\lambda \to 0^+$ in the filter of positive reals.
   - $\overline{H}(0)$ is `effectiveHamiltonian`, whose existence and uniqueness for periodic coercive $H$ is Theorem 4.3.
   - $H \in C(\mathbb{T}^n \times \mathbb{R}^n)$, coercive and convex in $p$ are the standing assumptions of Chapter 6. The book's coercivity $\min_y H(y, p) \to \infty$ is that of [[Periodic-Coercive-Hamiltonian]].
3. Vacuity check: the hypotheses are satisfiable, for example $H(y, p) = \lvert p\rvert^2 - V(y)$ with $V$ periodic and continuous, and $\overline{H}(0)$ is then the genuine cell constant. The conclusion is not trivial: the discounted solutions are those of the equation with $\lambda > 0$, and $\lambda^{-1}$ is of a positive number in the filter $\lambda \to 0^+$. No derivative, integral or junk value occurs.
4. No misprint was found. The label `eq: new formula v lam` of two displays is recorded as row 14 of `paper_registry/misprints/Tran2021.md`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.VanishingDiscountSelection`

**Lean:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_tendstoUniformly_discounted_add_effective`, in `PDEBase.HamiltonJacobi.VanishingDiscountSelection`

```lean
PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_tendstoUniformly_discounted_add_effective
  {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hconv : ∀ (y : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H y)) :
  ∃ v₀,
    Continuous v₀ ∧
      TendstoUniformly
        (fun lam y =>
          PDEBase.HamiltonJacobi.discountedCellSolution hH lam 0 y +
            PDEBase.HamiltonJacobi.effectiveHamiltonian hH 0 / lam)
        v₀ (nhdsWithin 0 (Set.Ioi 0))
```

**Proof record:** [[Vanishing-Discount-Selection.proof]]

## Lean dependencies

- [[Discounted-Cell-Solution]]
- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
<!-- generated:end -->
