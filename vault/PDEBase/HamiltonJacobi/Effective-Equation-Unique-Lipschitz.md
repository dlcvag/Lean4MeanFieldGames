---
type: "theorem"
title: "Uniqueness for the effective equation among Lipschitz solutions"
summary: "For a periodic coercive Hamiltonian H, two viscosity solutions of u_t + Hbar(Du) = 0 on (0, infinity) x R^n that are Lipschitz in space and time and have the same bounded initial datum coincide for t >= 0, with no Lipschitz hypothesis on H in p."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.effective_solution_unique_of_lipschitz"]
challenge: "Challenges.PDEBase.HamiltonJacobi.PeriodicHomogenizationExistence"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: ""
authored_by: ["claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]] and $\overline{H}$ its [[Effective-Hamiltonian]]. Let $u_0 : \mathbb{R}^n \to \mathbb{R}$ be bounded, and let $w_1, w_2 : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ be such that, for $i = 1, 2$,

- there are $L, C \ge 0$ with $\lvert w_i(t, x) - w_i(s, y) \rvert \le L \lVert x - y \rVert + C \lvert t - s \rvert$ for all $t, s \ge 0$ and $x, y$;
- $w_i$ is a [[Viscosity-Solution]] on $(0, \infty) \times \mathbb{R}^n$ of $\partial_t u + \overline{H}(Du) = 0$, the spatial gradient of a test function being turned into a vector by the Riesz isomorphism;
- $w_i(0, x) = u_0(x)$ for every $x$.

Then $w_1(t, x) = w_2(t, x)$ for all $t \ge 0$ and $x \in \mathbb{R}^n$.

## Why it matters

This is Step 3 of the proof of Theorem 4.7: the effective problem has only one Lipschitz solution, so every subsequential limit of the oscillating solutions is the same function. Part 2 of [[Periodic-Homogenization-Cauchy]] needs $H$ Lipschitz in $p$ for this; here only the standing assumptions are used, as in the book.

## Proof idea

$\overline{H}$ is continuous ([[Effective-Hamiltonian-Properties]]), so it is bounded and uniformly continuous on every ball of momenta, and, as it does not depend on $x$, on $\mathbb{R}^n \times B(0, R)$. Uniqueness among solutions Lipschitz in space and time ([[Cauchy-Existence-Uniqueness-No-Structure]], part 2) applies.

## Fidelity

1. Tran (2021), proof of Theorem 4.7, Step 3, `chapter-periodic.tex`, lines 534–535 ("As $\overline{H}$ is continuous and coercive, (4.13) has a unique Lipschitz solution"); the uniqueness used is that of Theorem 1.38, `chapter1-HJ.tex`, lines 1874–1918.
2. Differences from the book:
   - The book states uniqueness in one sentence within a proof. The Lean states it as a theorem, in the class of solutions Lipschitz in space and time for $t, s \ge 0$, with $u_0$ bounded.
   - Coercivity of $\overline{H}$, which the book mentions, is not needed for uniqueness and is not used.
3. Vacuity check: satisfiable ($H(y, q) = \lVert q \rVert$, $\overline{H}(q) = \lVert q \rVert$, $u_0 = 0$, $w_1 = w_2 = 0$). The hypotheses on $w_i$ are those of the existence result [[Periodic-Homogenization-Existence]], which supplies such a solution for every bounded Lipschitz $u_0$. No integral, infimum, supremum or division appears.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns Theorem 4.7.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.PeriodicHomogenizationExistence`

**Lean:** `PDEBase.HamiltonJacobi.effective_solution_unique_of_lipschitz`, in `PDEBase.HamiltonJacobi.PeriodicHomogenizationExistence`

```lean
PDEBase.HamiltonJacobi.effective_solution_unique_of_lipschitz {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu₀_bdd : ∃ M, ∀ (x : EuclideanSpace ℝ (Fin n)), |u₀ x| ≤ M)
  {w₁ w₂ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  (hw₁_lip :
    ∃ L C,
      0 ≤ L ∧
        0 ≤ C ∧
          ∀ (t : ℝ),
            0 ≤ t →
              ∀ (s : ℝ),
                0 ≤ s →
                  ∀ (x y : EuclideanSpace ℝ (Fin n)),
                    |w₁ (t, x) - w₁ (s, y)| ≤ L * ‖x - y‖ + C * |t - s|)
  (hw₂_lip :
    ∃ L C,
      0 ≤ L ∧
        0 ≤ C ∧
          ∀ (t : ℝ),
            0 ≤ t →
              ∀ (s : ℝ),
                0 ≤ s →
                  ∀ (x y : EuclideanSpace ℝ (Fin n)),
                    |w₂ (t, x) - w₂ (s, y)| ≤ L * ‖x - y‖ + C * |t - s|)
  (hs₁ :
    PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
      (fun x x_1 ℓ =>
        PDEBase.HamiltonJacobi.effectiveHamiltonian hH
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ))
      w₁)
  (hs₂ :
    PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
      (fun x x_1 ℓ =>
        PDEBase.HamiltonJacobi.effectiveHamiltonian hH
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ))
      w₂)
  (hi₁ : ∀ (x : EuclideanSpace ℝ (Fin n)), w₁ (0, x) = u₀ x)
  (hi₂ : ∀ (x : EuclideanSpace ℝ (Fin n)), w₂ (0, x) = u₀ x) (t : ℝ) :
  0 ≤ t → ∀ (x : EuclideanSpace ℝ (Fin n)), w₁ (t, x) = w₂ (t, x)
```

**Proof record:** [[Effective-Equation-Unique-Lipschitz.proof]]

## Lean dependencies

- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Viscosity-Solution]]
<!-- generated:end -->
