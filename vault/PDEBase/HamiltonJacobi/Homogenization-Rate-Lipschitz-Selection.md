---
type: "theorem"
title: "Rate eps^(1/2) in periodic homogenization when cell solutions can be chosen Lipschitz in p"
summary: "If the cell problems have solutions v(y, p) that depend Lipschitz-continuously on p in the uniform norm, then |u^eps - u| <= C eps^(1/2) on [0, T] x R^n."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.homogenization_rate_sqrt_of_lipschitz_selection"]
challenge: "Challenges.PDEBase.HamiltonJacobi.HomogenizationRate"
task: "TRAN-THM-4-40"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]] that is $C^1$ on $\mathbb{R}^n \times \mathbb{R}^n$, with [[Effective-Hamiltonian]] $\overline{H}$, and let $u_0$ be bounded and Lipschitz. For $\varepsilon > 0$ let $u^\varepsilon$ be a [[Viscosity-Solution]] on $(0, \infty) \times \mathbb{R}^n$ of $u_t + H(x/\varepsilon, Du) = 0$ with $u^\varepsilon(0, \cdot) = u_0$, and let $u$ be a viscosity solution there of $u_t + \overline{H}(Du) = 0$ with $u(0, \cdot) = u_0$, all [[Bounded-Lipschitz-On-Strips|bounded and Lipschitz on every strip]]. The gradient of a test function is turned into a vector by the Riesz isomorphism. Assume moreover that there are $v : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, written $v(y, p)$, and $L$ such that for every $p$ the function $v(\cdot, p)$ is continuous, [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]] and a [[Cell-Solution|solution of the cell problem]] $H(y, p + Dv) = \overline{H}(p)$, and $\lvert v(y, p) - v(y, q) \rvert \le L \lvert p - q \rvert$ for all $y, p, q$. Then for every $T > 0$ there is $C$ with $\lvert u^\varepsilon(t, x) - u(t, x) \rvert \le C \varepsilon^{1/2}$ for all $\varepsilon > 0$, $t \in [0, T]$ and $x \in \mathbb{R}^n$.

## Why it matters

It shows that the loss in the rate $\varepsilon^{1/3}$ of [[Homogenization-Rate-Cube-Root]] comes from the discount approximation of correctors. The selection condition is strong and fails in some examples (Section 4.8 of the book, [[Cell-Problem-Nonuniqueness-Examples]]).

## Proof idea

As for Theorem 4.37, doubling the variables with the auxiliary function $u^\varepsilon(x, t) - u(y, s) - \varepsilon v(x/\varepsilon, (x - y)/\varepsilon^\beta) - (\lvert x - y \rvert^2 + \lvert t - s \rvert^2)/(2\varepsilon^\beta) - K(t + s)$, now with the true correctors, so that only one parameter $\beta$ remains; $\beta = 1/2$ gives $\varepsilon^{1/2}$.

## Fidelity

1. Tran (2021), Theorem 4.40 (`thm:CDI rate improvement`), `chapter-periodic.tex`, statement lines 2618–2629, with the condition `eq:Lipschitz selection of cell problems`, lines 2607–2613, and proof lines 2632–2700.
2. Differences from the book: the book's "$p \mapsto v(\cdot, p)$ is Lipschitz" is read in the uniform norm, as its proof uses it. "The unique solution" is any solution bounded and Lipschitz on every strip with the right initial value, the class in which solutions are unique. $u_0 \in \mathrm{BUC} \cap \mathrm{Lip}$ is "bounded and Lipschitz". The constant is chosen after $H$, the selection, $u_0$ and $T$.
3. Vacuity check: the hypotheses can be met ($H(y, p) = \lvert p \rvert^2$, where $v = 0$ is a Lipschitz selection, $u_0 = 0$, $u^\varepsilon = u = 0$). Powers are real powers of $\varepsilon > 0$. No junk value occurs.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.HomogenizationRate`

**Lean:** `PDEBase.HamiltonJacobi.homogenization_rate_sqrt_of_lipschitz_selection`, in `PDEBase.HamiltonJacobi.HomogenizationRate`

```lean
PDEBase.HamiltonJacobi.homogenization_rate_sqrt_of_lipschitz_selection {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hC1 : ContDiff ℝ 1 (Function.uncurry H))
  {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
  (hv_cont : ∀ (p : EuclideanSpace ℝ (Fin n)), Continuous fun y => v y p)
  (hv_per : ∀ (p : EuclideanSpace ℝ (Fin n)), AnalysisBase.Domains.IsPeriodic fun y => v y p)
  (hv_cell :
    ∀ (p : EuclideanSpace ℝ (Fin n)),
      PDEBase.HamiltonJacobi.IsCellSolution H p (PDEBase.HamiltonJacobi.effectiveHamiltonian hH p)
        fun y => v y p)
  (hv_lip : ∀ (y p q : EuclideanSpace ℝ (Fin n)), |v y p - v y q| ≤ L * ‖p - q‖)
  {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀b : Bornology.IsBounded (Set.range u₀)) {K : NNReal}
  (hu₀L : LipschitzWith K u₀) {uE : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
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
          ∀ (x : EuclideanSpace ℝ (Fin n)), |uE ε (t, x) - u (t, x)| ≤ C * ε ^ (1 / 2)
```

**Proof record:** [[Homogenization-Rate-Lipschitz-Selection.proof]]

## Lean dependencies

- [[Bounded-Lipschitz-On-Strips]]
- [[Cell-Solution]]
- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Smooth-Periodic-Function]]
- [[Viscosity-Solution]]
<!-- generated:end -->
