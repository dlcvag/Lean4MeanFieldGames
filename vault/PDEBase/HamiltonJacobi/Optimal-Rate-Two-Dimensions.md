---
type: "theorem"
title: "Optimal rate O(eps) of homogenization in two dimensions for positively homogeneous Hamiltonians"
summary: "In dimension two, for H periodic, coercive, convex and positively homogeneous of degree k >= 1 in p, and bounded Lipschitz data, |u^eps - u| <= C eps on [0, infinity) x R^2."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.homogenization_rate_two_dim"]
challenge: "Challenges.PDEBase.HamiltonJacobi.OptimalRateTwoDim"
task: "TRAN-THM-6-26"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $n = 2$, and let $H$ be a [[Periodic-Coercive-Hamiltonian]], convex in $p$ and positively homogeneous of degree $k$ in $p$: $H(y, \lambda p) = \lambda^k H(y, p)$ for all $\lambda \ge 0$, $y$, $p$. Let $\overline{H}$ be its [[Effective-Hamiltonian]]. Assume $k \ge 1$, and let $K \ge 0$. Then there is $C$ with the following property. Let $u_0$ be bounded and $K$-Lipschitz, for $\varepsilon > 0$ let $u^\varepsilon$ be a [[Viscosity-Solution]] on $(0, \infty) \times \mathbb{R}^2$ of $u_t + H(x/\varepsilon, Du) = 0$ with $u^\varepsilon(0, \cdot) = u_0$, and $u$ one of $u_t + \overline{H}(Du) = 0$ with $u(0, \cdot) = u_0$, all [[Bounded-Lipschitz-On-Strips|bounded and Lipschitz on every strip]]. Then $\lvert u^\varepsilon(t, x) - u(t, x) \rvert \le C \varepsilon$ for all $\varepsilon > 0$, $t \ge 0$ and $x \in \mathbb{R}^2$.

## Why it matters

For $k = 1$ this is front propagation in a periodic medium, one of the most physical cases of homogenization, and the rate is optimal. The proof needs two-dimensional Aubry–Mather theory.

## Proof idea

Sketched in Appendix G of the book. The lower bound holds in every dimension. For the upper bound, by approximation $H(y, \cdot)$ is smooth away from $0$ with strictly convex level curves. On the level set $\overline{H} = 1$, orbits of the Mather set stay within bounded distance of straight lines (a Hedlund-type bound, [[Global-Characteristic-Unit-Level]]); homogeneity transports this to every $p$ when $k > 1$ ([[Global-Characteristic-Bound]]), and the argument of Lemma 6.20 with these global characteristics gives the upper bound $C\varepsilon$ ([[Optimal-Rate-From-Characteristics]]).

## Fidelity

1. Tran (2021), Theorem 6.26 (`thm:rate 2d`), `chapter-convextorus.tex`, statement lines 1354–1363; the proof is only sketched (Appendix G, `appendix-2d-rate.tex`), with details in Mitake, Tran and Yu, which the book cites.
2. Misprint: the book assumes `eq: H Tonelli` together with homogeneity of degree $k \ge 1$. These are compatible only for $k = 2$, since homogeneity makes $D^2_{pp} H(y, \cdot)$ homogeneous of degree $k - 2$, and for $k = 1$ Euler's identity gives $D^2_{pp} H(y, p)\, p = 0$, against $D^2_{pp} H \ge \theta I$. As printed the theorem is vacuous for $k \ne 2$, including the front propagation case $k = 1$ that the book singles out. Appendix G works with $H$ smooth only away from $p = 0$ (lines 19–24). The statement uses the chapter's condition `condition H convex in torus` (lines 19–25: continuity, uniform coercivity, convexity in $p$) with homogeneity (row 51 of `paper_registry/misprints/Tran2021.md`).
3. Other differences: the book calls the initial datum $g$ here and $u_0$ in Theorem 6.19; it is $u_0$. The constant depends on $H$ and the Lipschitz constant of $u_0$ in the book; here it is chosen after $H$ and a Lipschitz bound $K$ of $u_0$, and before $u_0$ and the solutions, so it is uniform over all bounded $K$-Lipschitz data.
4. Vacuity check: the hypotheses can be met ($H(y, p) = \lvert p \rvert^k$, $u_0 = 0$). The power $\lambda^k$ is a real power of $\lambda \ge 0$, with $0^k = 0$ for $k \ge 1$. No junk value occurs.

<!-- generated:start -->
## Formal status

**Label:** Queued
**Evidence:** stated. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.OptimalRateTwoDim`

**Lean:** `PDEBase.HamiltonJacobi.homogenization_rate_two_dim`, in `Challenges.PDEBase.HamiltonJacobi.OptimalRateTwoDim`

```lean
PDEBase.HamiltonJacobi.homogenization_rate_two_dim {k : ℝ}
  {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hconv : ∀ (y : EuclideanSpace ℝ (Fin 2)), ConvexOn ℝ Set.univ (H y)) (hk : 1 ≤ k)
  (hhom :
    ∀ (lam : ℝ), 0 ≤ lam → ∀ (y p : EuclideanSpace ℝ (Fin 2)), H y (lam • p) = lam ^ k * H y p)
  (K : NNReal) :
  ∃ C,
    ∀ (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ),
      Bornology.IsBounded (Set.range u₀) →
        LipschitzWith K u₀ →
          ∀ (uE : ℝ → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (u : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ),
            (∀ (ε : ℝ),
                0 < ε →
                  PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
                    (fun x x_1 ℓ =>
                      H (ε⁻¹ • x_1)
                        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm ℓ))
                    (uE ε)) →
              (∀ (ε : ℝ), 0 < ε → ∀ (x : EuclideanSpace ℝ (Fin 2)), uE ε (0, x) = u₀ x) →
                (∀ (ε : ℝ), 0 < ε → PDEBase.HamiltonJacobi.IsBoundedLipschitzOnStrips (uE ε)) →
                  PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
                      (fun x x_1 ℓ =>
                        PDEBase.HamiltonJacobi.effectiveHamiltonian hH
                          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm ℓ))
                      u →
                    (∀ (x : EuclideanSpace ℝ (Fin 2)), u (0, x) = u₀ x) →
                      PDEBase.HamiltonJacobi.IsBoundedLipschitzOnStrips u →
                        ∀ (ε : ℝ),
                          0 < ε →
                            ∀ (t : ℝ),
                              0 ≤ t →
                                ∀ (x : EuclideanSpace ℝ (Fin 2)), |uE ε (t, x) - u (t, x)| ≤ C * ε
```

## Lean dependencies

- [[Bounded-Lipschitz-On-Strips]]
- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Viscosity-Solution]]
<!-- generated:end -->
