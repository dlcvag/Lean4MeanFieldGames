---
type: "theorem"
title: "Uniqueness for the Cauchy problem"
summary: "Under Lipschitz conditions on the Hamiltonian, two bounded uniformly continuous viscosity solutions of the time-dependent Hamilton-Jacobi equation on a time slab with the same initial values coincide."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.viscositySolution_unique"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscosityUniqueness"
sources: ["tranHamiltonJacobiEquationsTheory2021", "evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Under the hypotheses on $H_0$ of [[Viscosity-Comparison-Cauchy]] (the two Lipschitz conditions with a constant $C \ge 0$), let $T > 0$, let $g : \mathbb{R}^d \to \mathbb{R}$, and let $u, v$ be bounded and uniformly continuous on $[0, T] \times \mathbb{R}^d$, both [[Viscosity-Solution]]s of $\partial_t w + H_0(D_x w, x) = 0$ on $(0, T) \times \mathbb{R}^d$, with $u(0, \cdot) = v(0, \cdot) = g$. Then $u = v$ on $[0, T] \times \mathbb{R}^d$.

## Why it matters

It says that the Cauchy problem has at most one bounded uniformly continuous viscosity solution on each time slab, which is the uniqueness half of Tran's Theorem 1.36.

## Proof idea

Apply [[Viscosity-Comparison-Cauchy]] twice, once to the subsolution $u$ and the supersolution $v$, and once with the roles exchanged; the initial ordering holds in both directions because the initial values agree.

## Fidelity

1. Tran (2021), Corollary 1.24 (the uniqueness corollary after Theorem 1.23), `chapter1-HJ.tex`, lines 1216–1219, with its one-line proof.
2. Differences from the book:
   - The book says that two viscosity solutions of the Cauchy problem agree on $\mathbb{R}^n \times (0, \infty)$ and does not say in which function class; the proof is the comparison principle, which needs BUC on slabs. The Lean fixes the class: bounded and uniformly continuous on $[0, T] \times \mathbb{R}^d$, for a given $T > 0$, with the common initial datum stated as $u(0, \cdot) = v(0, \cdot) = g$. The statement on $\mathbb{R}^n \times (0, \infty)$ follows by applying it for every $T$ (restricting a solution on $(0, T')$ to $(0, T)$ for $T < T'$ is `isViscositySolution_mono`); that wrapper is not itself stated in the library.
   - As in [[Viscosity-Comparison-Cauchy]]: momentum-first $H_0(p, x)$, time-dependent definition on the open set $(0, T)$, `C ≥ 0`, and the initial condition is a hypothesis outside the definition of a solution.
3. Vacuity check: the hypotheses are satisfiable (take $H_0 = 0$, $C = 0$, $u = v = g = 0$). No division, integral or unbounded quantity appears in the statement.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Corollary 1.24.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscosityUniqueness`

**Lean:** `PDEBase.HamiltonJacobi.viscositySolution_unique`, in `PDEBase.HamiltonJacobi.ViscosityUniqueness`

```lean
PDEBase.HamiltonJacobi.viscositySolution_unique {d : ℕ} {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
  {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
  (hHp :
    ∀ (p q : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin d)),
      |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
  (hHx :
    ∀ (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x y : EuclideanSpace ℝ (Fin d)),
      |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
  {g : EuclideanSpace ℝ (Fin d) → ℝ} {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  (hu_bdd : Bornology.IsBounded (u '' Set.Icc 0 T ×ˢ Set.univ))
  (hu_uc : UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
  (hv_bdd : Bornology.IsBounded (v '' Set.Icc 0 T ×ˢ Set.univ))
  (hv_uc : UniformContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
  (hu_sol : PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioo 0 T) (fun x x_1 p => H₀ p x_1) u)
  (hv_sol : PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioo 0 T) (fun x x_1 p => H₀ p x_1) v)
  (hu_init : ∀ (x : EuclideanSpace ℝ (Fin d)), u (0, x) = g x)
  (hv_init : ∀ (x : EuclideanSpace ℝ (Fin d)), v (0, x) = g x) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
  p ∈ Set.Icc 0 T ×ˢ Set.univ → u p = v p
```

**Proof record:** [[Viscosity-Uniqueness-Cauchy.proof]]

## Lean dependencies

- [[Viscosity-Solution]]
<!-- generated:end -->
