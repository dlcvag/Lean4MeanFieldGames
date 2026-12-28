---
type: "theorem"
title: "Optimal rate O(eps) of homogenization in one dimension"
summary: "In dimension one, for H periodic, coercive and Tonelli and bounded Lipschitz data, |u^eps - u| <= C eps on [0, infinity) x R."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.homogenization_rate_one_dim"]
challenge: "Challenges.PDEBase.HamiltonJacobi.OptimalRate"
task: "TRAN-THM-6-22"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $n = 1$. Let $H$ be a [[Periodic-Coercive-Hamiltonian]] that is a [[Tonelli-Hamiltonian]], with [[Effective-Hamiltonian]] $\overline{H}$, and let $K \ge 0$. Then there is $C$ with the following property. Let $u_0$ be bounded and $K$-Lipschitz. For $\varepsilon > 0$ let $u^\varepsilon$ be a [[Viscosity-Solution]] on $(0, \infty) \times \mathbb{R}$ of $u_t + H(x/\varepsilon, Du) = 0$ with $u^\varepsilon(0, \cdot) = u_0$, and $u$ one of $u_t + \overline{H}(Du) = 0$ with $u(0, \cdot) = u_0$, all [[Bounded-Lipschitz-On-Strips|bounded and Lipschitz on every strip]]. Then $\lvert u^\varepsilon(t, x) - u(t, x) \rvert \le C \varepsilon$ for all $\varepsilon > 0$, $t \ge 0$ and $x \in \mathbb{R}$.

## Why it matters

In one dimension the rate is unconditionally optimal, in contrast with the conditional upper bounds of Theorem 6.19 of the book in higher dimensions.

## Proof idea

The lower bound $u^\varepsilon \ge u - C\varepsilon$ holds in every dimension (Theorem 6.19 (i)). For the upper bound, $\overline{H}$ is $C^1$ in one dimension, and every backward characteristic converges at rate $1/\lvert t \rvert$ ([[Backward-Characteristic-Rate-One-Dimension]]), so [[Optimal-Rate-From-Characteristics]] applies.

## Fidelity

Tran (2021), Theorem 6.22 (`thm:rate 1d`), `chapter-convextorus.tex`, statement lines 1194–1203, proof lines 1206–1222. The book's constant depends on $H$ and $\lVert Du_0 \rVert_\infty$ only; here it is chosen after $H$ and a Lipschitz bound $K$ of $u_0$, and before $u_0$ and the solutions, so it is uniform over all bounded $K$-Lipschitz data. A Lipschitz bound $K$ in place of the optimal constant $\lVert Du_0 \rVert_\infty$ says the same, since a constant for $K$ serves every smaller Lipschitz constant. Both halves of the book's proof give such a constant: the lower bound uses $u_0 - u_0(0)$, bounded by $K\lvert x \rvert$, and the upper bound uses only $K$ and the constant $1$ of Lemma 6.23. The book's $L^\infty$ norm over $\mathbb{R} \times [0, \infty)$ is the bound at every point, since the functions are continuous on the strips.

Vacuity check: the hypotheses can be met ($H(y, q) = \frac12 \lvert q \rvert^2$, $u_0 = 0$, $u^\varepsilon = u = 0$). No junk value occurs.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.OptimalRate`

**Lean:** `PDEBase.HamiltonJacobi.homogenization_rate_one_dim`, in `PDEBase.HamiltonJacobi.OptimalRate`

```lean
PDEBase.HamiltonJacobi.homogenization_rate_one_dim {θ : ℝ}
  {H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hT : PDEBase.HamiltonJacobi.IsTonelliHamiltonian H θ) (K : NNReal) :
  ∃ C,
    ∀ (u₀ : EuclideanSpace ℝ (Fin 1) → ℝ),
      Bornology.IsBounded (Set.range u₀) →
        LipschitzWith K u₀ →
          ∀ (uE : ℝ → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ) (u : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ),
            (∀ (ε : ℝ),
                0 < ε →
                  PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
                    (fun x x_1 ℓ =>
                      H (ε⁻¹ • x_1)
                        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm ℓ))
                    (uE ε)) →
              (∀ (ε : ℝ), 0 < ε → ∀ (x : EuclideanSpace ℝ (Fin 1)), uE ε (0, x) = u₀ x) →
                (∀ (ε : ℝ), 0 < ε → PDEBase.HamiltonJacobi.IsBoundedLipschitzOnStrips (uE ε)) →
                  PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
                      (fun x x_1 ℓ =>
                        PDEBase.HamiltonJacobi.effectiveHamiltonian hH
                          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm ℓ))
                      u →
                    (∀ (x : EuclideanSpace ℝ (Fin 1)), u (0, x) = u₀ x) →
                      PDEBase.HamiltonJacobi.IsBoundedLipschitzOnStrips u →
                        ∀ (ε : ℝ),
                          0 < ε →
                            ∀ (t : ℝ),
                              0 ≤ t →
                                ∀ (x : EuclideanSpace ℝ (Fin 1)), |uE ε (t, x) - u (t, x)| ≤ C * ε
```

**Proof record:** [[Optimal-Rate-One-Dimension.proof]]

## Lean dependencies

- [[Bounded-Lipschitz-On-Strips]]
- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Tonelli-Hamiltonian]]
- [[Viscosity-Solution]]
<!-- generated:end -->
