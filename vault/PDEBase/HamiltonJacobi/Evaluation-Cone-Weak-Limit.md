---
type: "theorem"
title: "Weak limits of functionals nonnegative on the discounted evaluation cones are nonnegative on the cell cone"
summary: "If linear functionals on the periodic costs are nonnegative on the cones G_{z,λ_j} with λ_j > 0 tending to 0, and converge pointwise to a functional, then the limit is nonnegative on G_0."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "duality", "vanishing-discount"]
aliases: ["Lemma 6.8 of Tran"]
lean: ["PDEBase.HamiltonJacobi.nonneg_on_evalConeZero_of_weak_limit"]
challenge: "Challenges.PDEBase.HamiltonJacobi.VanishingDiscountSelection"
task: "TRAN-LEM-6-8"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $h > 0$ and $z \in \mathbb{R}^n$. Let $\mathcal{C}_h$ be the space of [[Periodic-Cost-Hamiltonian|periodic costs]] on the ball of radius $h$, and let $\mathcal{G}_{z, \lambda}$ and $\mathcal{G}_0$ be the [[Evaluation-Cones|evaluation cones]]. Let $\lambda_j > 0$ with $\lambda_j \to 0$. For each $j$ let $\Lambda_j : \mathcal{C}_h \to \mathbb{R}$ be a real-linear functional with $\Lambda_j(f) \ge 0$ for every $f \in \mathcal{C}_h \cap \mathcal{G}_{z, \lambda_j}$, and let $\Lambda : \mathcal{C}_h \to \mathbb{R}$ be a real-linear functional with $\Lambda_j(f) \to \Lambda(f)$ for every $f \in \mathcal{C}_h$. Then $\Lambda(f) \ge 0$ for every $f \in \mathcal{C}_h \cap \mathcal{G}_0$.

## Why it matters

Read with measures, $\Lambda_j(f) = \int f \, d\mu_j$, it says that a weak limit of measures in the dual cones $\mathcal{G}_{z,\lambda_j}'$ lies in $\mathcal{G}_0'$. It is the compactness step of the selection argument for the vanishing discount: the minimizing measures of $\lambda_j v^{\lambda_j}(z)$ converge, along a subsequence, to a measure in the dual cone of $\mathcal{G}_0$ ([[Vanishing-Discount-Selection]]).

## Proof idea

Let $f \in \mathcal{G}_0$, so $f = \varphi$ with $(\varphi, u) \in \mathcal{F}_0$. Then $(\varphi + \lambda_j u, u) \in \mathcal{F}_{\lambda_j}$, because $H_{\varphi + \lambda_j u}(y, p) = H_\varphi(y, p) - \lambda_j u(y)$, so $\varphi + \lambda_j(u - u(z)) \in \mathcal{G}_{z,\lambda_j}$ and $\Lambda_j(\varphi) \ge \lambda_j\Lambda_j(u(z) - u)$. The right side tends to $0$ because $\Lambda_j(u(z) - u)$ converges, and the left side tends to $\Lambda(\varphi)$.

## Fidelity

1. Tran (2021), Lemma 6.8 (`lem: measures stab`), `chapter-convextorus.tex`, statement lines 430–436, proof lines 438–449.
2. Differences from the book:
   - **Functionals, not measures,** as in [[Cell-Evaluation-Cone-Holonomy]]: the book's $\mu_j \in \mathcal{G}_{z,\lambda_j}'$ are Radon measures on $\mathbb{T}^n \times \overline{B}_h$, the dual cone is the set of measures with $\langle\mu, f\rangle \ge 0$ on the cone, and the weak convergence is $\langle\mu_j, f\rangle \to \langle\mu, f\rangle$ for $f \in C(\mathbb{T}^n \times \overline{B}_h)$. Here the same conditions are asked of real-linear functionals on $\mathcal{C}_h$, the periodic lifts of those functions, with neither positivity nor continuity assumed. A measure gives such a functional, so the Lean statement implies the book's.
   - **The cones live in $\mathcal{C}_h$.** The Lean cones are sets of functions on $\mathbb{R}^n \times \mathbb{R}^n$ and the condition is imposed on the elements of $\mathcal{C}_h$ only, as the functionals are defined there; the cone $\mathcal{G}_{z,\lambda}$ of the book lies in $C(\mathbb{T}^n \times \overline{B}_h)$.
   - The book's $z \in \mathbb{T}^n$ is $z \in \mathbb{R}^n$, the sets being periodic. $\lambda_j$ is a sequence indexed by $\mathbb{N}$.
3. Vacuity check: the hypotheses are satisfiable, for example $\Lambda_j = \Lambda = 0$, and not trivially so: $\Lambda_j(f) = \int_{[0,1]^n} f(y, 0)\,dy$ is nonnegative on every $\mathcal{G}_{z,\lambda}$ and on $\mathcal{G}_0$ (see [[Cell-Evaluation-Cone-Holonomy]]). The conclusion is a statement about the functional $\Lambda$ only. No derivative, integral or junk value occurs.
4. No misprint was found.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.VanishingDiscountSelection`

**Lean:** `PDEBase.HamiltonJacobi.nonneg_on_evalConeZero_of_weak_limit`, in `PDEBase.HamiltonJacobi.VanishingDiscountSelection`

```lean
PDEBase.HamiltonJacobi.nonneg_on_evalConeZero_of_weak_limit {n : ℕ} {h : ℝ} (hh : 0 < h)
  (z : EuclideanSpace ℝ (Fin n)) {lam : ℕ → ℝ} (hlam_pos : ∀ (j : ℕ), 0 < lam j)
  (hlam : Filter.Tendsto lam Filter.atTop (nhds 0))
  (ℓ : ℕ → ↥(PDEBase.HamiltonJacobi.PeriodicContinuousBall n h) →ₗ[ℝ] ℝ)
  (hℓ :
    ∀ (j : ℕ) (f : ↥(PDEBase.HamiltonJacobi.PeriodicContinuousBall n h)),
      ↑f ∈ PDEBase.HamiltonJacobi.evalCone h z (lam j) → 0 ≤ (ℓ j) f)
  (ℓ₀ : ↥(PDEBase.HamiltonJacobi.PeriodicContinuousBall n h) →ₗ[ℝ] ℝ)
  (hconv :
    ∀ (f : ↥(PDEBase.HamiltonJacobi.PeriodicContinuousBall n h)),
      Filter.Tendsto (fun j => (ℓ j) f) Filter.atTop (nhds (ℓ₀ f)))
  (f : ↥(PDEBase.HamiltonJacobi.PeriodicContinuousBall n h)) :
  ↑f ∈ PDEBase.HamiltonJacobi.evalConeZero h → 0 ≤ ℓ₀ f
```

**Proof record:** [[Evaluation-Cone-Weak-Limit.proof]]

## Lean dependencies

- [[Evaluation-Cones]]
- [[Periodic-Cost-Hamiltonian]]
<!-- generated:end -->
