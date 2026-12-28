---
type: "theorem"
title: "Rate eps^(1/3) in periodic homogenization of the Cauchy problem (Capuzzo-Dolcetta and Ishii)"
summary: "For H periodic, coercive and C^1 and bounded Lipschitz data, |u^eps - u| <= C eps^(1/3) on [0, T] x R^n."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.homogenization_rate_cube_root"]
challenge: "Challenges.PDEBase.HamiltonJacobi.HomogenizationRate"
task: "TRAN-THM-4-37"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]] that is $C^1$ on $\mathbb{R}^n \times \mathbb{R}^n$, with [[Effective-Hamiltonian]] $\overline{H}$, and let $u_0$ be bounded and Lipschitz. For $\varepsilon > 0$ let $u^\varepsilon$ be a [[Viscosity-Solution]] on $(0, \infty) \times \mathbb{R}^n$ of $u_t + H(x/\varepsilon, Du) = 0$ with $u^\varepsilon(0, \cdot) = u_0$, and let $u$ be a viscosity solution there of $u_t + \overline{H}(Du) = 0$ with $u(0, \cdot) = u_0$, all [[Bounded-Lipschitz-On-Strips|bounded and Lipschitz on every strip]]. The gradient of a test function is turned into a vector by the Riesz isomorphism.

For every $T > 0$ there is $C$ with $\lvert u^\varepsilon(t, x) - u(t, x) \rvert \le C \varepsilon^{1/3}$ for all $\varepsilon > 0$, $t \in [0, T]$ and $x \in \mathbb{R}^n$.

## Why it matters

Homogenization (Theorem 4.7) says $u^\varepsilon \to u$; these are the first quantitative versions, for general nonconvex $H$. The optimal rate $O(\varepsilon)$ is known only in special cases ([[Optimal-Rate-One-Dimension]], [[Optimal-Rate-Two-Dimensions]]).

## Proof idea

Doubling of variables with the discounted correctors as perturbed test functions. With $v^\lambda$ the solution of $\lambda v + H(y, p + Dv) = 0$, Lipschitz in $p$ with constant $C/\lambda$ and with $\lvert \lambda v^\lambda + \overline{H}(p) \rvert \le C\lambda$ (Lemma 4.38, [[Discounted-Cell-Rate-Uniform]]), compare $u^\varepsilon(x, t) - u(y, s) - \varepsilon v^\lambda(x/\varepsilon, (x - y)/\varepsilon^\beta) - (\lvert x - y \rvert^2 + \lvert t - s \rvert^2)/(2\varepsilon^\beta) - K(t + s)$, and optimize $\lambda = \varepsilon^\theta$ and $\beta$: the error terms are $\varepsilon^\theta$ and $\varepsilon^{1 - \theta - \beta}$, and $\theta = \beta = 1/3$ (the book's choice, `chapter-periodic.tex`, line 2565) makes both $\varepsilon^{1/3}$. With a Lipschitz selection of correctors the rate improves to $\varepsilon^{1/2}$ ([[Homogenization-Rate-Lipschitz-Selection]]).

## Fidelity

1. Tran (2021), Theorem 4.37 (`thm:CDI rate`), `chapter-periodic.tex`, statement lines 2386–2408, proof lines 2460–2577. The method is from Capuzzo-Dolcetta and Ishii, as the book says.
2. Differences from the book: "the unique viscosity solution" is any viscosity solution bounded and Lipschitz on every strip with the right initial value; in that class solutions are unique and the book's solutions belong to it, so the statements say the same. The book's $u_0 \in \mathrm{BUC} \cap \mathrm{Lip}$ is "bounded and Lipschitz". The constant $C$ is chosen after $H$, $u_0$ and $T$ and before $\varepsilon$, $t$, $x$, as the book's dependence says.
3. Vacuity check: the hypotheses can be met ($H(y, p) = \lvert p \rvert^2$, $u_0 = 0$, $u^\varepsilon = u = 0$). Powers are real powers of $\varepsilon > 0$, so no junk value occurs. No integral appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.HomogenizationRate`

**Lean:** `PDEBase.HamiltonJacobi.homogenization_rate_cube_root`, in `PDEBase.HamiltonJacobi.HomogenizationRate`

```lean
PDEBase.HamiltonJacobi.homogenization_rate_cube_root {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hC1 : ContDiff ℝ 1 (Function.uncurry H)) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu₀b : Bornology.IsBounded (Set.range u₀)) {K : NNReal} (hu₀L : LipschitzWith K u₀)
  {uE : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  (hsol :
    ∀ (ε : ℝ),
      0 < ε →
        PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
          (fun x x_1 ℓ =>
            H (ε⁻¹ • x_1) ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ))
          (uE ε))
  (hinit : ∀ (ε : ℝ), 0 < ε → ∀ (x : EuclideanSpace ℝ (Fin n)), uE ε (0, x) = u₀ x)
  (hstrip : ∀ (ε : ℝ), 0 < ε → PDEBase.HamiltonJacobi.IsBoundedLipschitzOnStrips (uE ε))
  (hu :
    PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
      (fun x x_1 ℓ =>
        PDEBase.HamiltonJacobi.effectiveHamiltonian hH
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ))
      u)
  (hu_init : ∀ (x : EuclideanSpace ℝ (Fin n)), u (0, x) = u₀ x)
  (hu_strip : PDEBase.HamiltonJacobi.IsBoundedLipschitzOnStrips u) {T : ℝ} (hT : 0 < T) :
  ∃ C,
    ∀ (ε : ℝ),
      0 < ε →
        ∀ t ∈ Set.Icc 0 T,
          ∀ (x : EuclideanSpace ℝ (Fin n)), |uE ε (t, x) - u (t, x)| ≤ C * ε ^ (1 / 3)
```

**Proof record:** [[Homogenization-Rate-Cube-Root.proof]]

## Lean dependencies

- [[Bounded-Lipschitz-On-Strips]]
- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Viscosity-Solution]]
<!-- generated:end -->
