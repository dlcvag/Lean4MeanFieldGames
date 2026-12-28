---
type: "theorem"
title: "Optimal upper rate from a uniform rate for backward characteristics"
summary: "If Hbar is C^1 and for |p| <= Lip(u_0) some cell solution has a backward characteristic with |(xi(s) - xi(0))/s - DHbar(p)| <= C/|s|, then u^eps <= u + C eps everywhere."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.upper_rate_of_backwardCharacteristic_rate"]
challenge: "Challenges.PDEBase.HamiltonJacobi.OptimalRate"
task: "TRAN-COR-6-21"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]] that is a [[Tonelli-Hamiltonian]], with [[Effective-Hamiltonian]] $\overline{H}$, and let $u_0$ be bounded and Lipschitz. For $\varepsilon > 0$ let $u^\varepsilon$ be a [[Viscosity-Solution]] on $(0, \infty) \times \mathbb{R}^n$ of $u_t + H(x/\varepsilon, Du) = 0$ with $u^\varepsilon(0, \cdot) = u_0$, and $u$ one of $u_t + \overline{H}(Du) = 0$ with $u(0, \cdot) = u_0$, all [[Bounded-Lipschitz-On-Strips|bounded and Lipschitz on every strip]]. Let $K$ be a Lipschitz constant of $u_0$. Assume that $\overline{H}$ is $C^1$ and that there is $C$ such that for every $p$ with $\lvert p \rvert \le K$ there are a continuous [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]] [[Cell-Solution|solution]] $v$ of the cell problem at $p$ and a [[Backward-Characteristic]] $\xi$ of $v$ (at level $\overline{H}(p)$) with
$$\Big\lvert \frac{\xi(s) - \xi(0)}{s} - D\overline{H}(p) \Big\rvert \le \frac{C}{\lvert s \rvert} \qquad \text{for all } s < 0.$$
Then there is $C'$ with $u^\varepsilon(t, x) \le u(t, x) + C' \varepsilon$ for all $\varepsilon > 0$, $t \ge 0$ and $x \in \mathbb{R}^n$.

## Why it matters

It reduces the optimal upper bound in convex homogenization to a property of backward characteristics, which can be checked in dimension one ([[Backward-Characteristic-Rate-One-Dimension]]) and, for homogeneous Hamiltonians, in dimension two ([[Global-Characteristic-Bound]]).

## Proof idea

By Lemma 6.20 of the book with $\alpha = 1$: at a point $(x, t)$ where $u$ is differentiable, with $p = Du(x, t)$, the Hopf–Lax formula gives a minimizer $y_0$ with $-y_0/t = D\overline{H}(p)$ (after translating $x$ to $0$), and the optimal control formula for $u^\varepsilon$, tested with the rescaled backward characteristic $\varepsilon \xi(\cdot/\varepsilon)$, gives $u^\varepsilon(x, t) \le u(x, t) + C \varepsilon$, using the bound on $\xi$ and the oscillation of $v$. Since $\lvert Du \rvert \le K$ and $u$ is differentiable almost everywhere, approximation extends the bound to every point.

## Fidelity

1. Tran (2021), Corollary 6.21 (`cor:optimal-rate`), `chapter-convextorus.tex`, lines 1169–1179, derived from Lemma 6.20 (lines 1100–1167) "and approximations".
2. Differences from the book: the standing assumptions of Section 6.4 (lines 920–922: $H$ Tonelli, $u_0 \in \mathrm{BUC} \cap \mathrm{Lip}$), which the statement does not repeat, are written out. The book's $\lVert Du_0 \rVert_{L^\infty}$ is a Lipschitz constant $K$ of $u_0$; for any Lipschitz constant the statement is equivalent, since the smallest one is a Lipschitz constant and a larger $K$ only asks the hypothesis on a larger ball. The solutions are taken in the class where they are unique ([[Bounded-Lipschitz-On-Strips]]). $D\overline{H}(p)$ is Mathlib's gradient, a true derivative since $\overline{H}$ is $C^1$.
3. Vacuity check: the hypotheses can be met ($H = \frac12 \lvert q \rvert^2$, where $v = 0$ and straight lines give the bound with any $C \ge 0$, and $u^\varepsilon = u$ is the Hopf–Lax solution). The quotient is only for $s < 0$. No junk value occurs.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.OptimalRate`

**Lean:** `PDEBase.HamiltonJacobi.upper_rate_of_backwardCharacteristic_rate`, in `PDEBase.HamiltonJacobi.OptimalRate`

```lean
PDEBase.HamiltonJacobi.upper_rate_of_backwardCharacteristic_rate {n : ℕ} {θ : ℝ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hT : PDEBase.HamiltonJacobi.IsTonelliHamiltonian H θ)
  (hHbar : ContDiff ℝ 1 (PDEBase.HamiltonJacobi.effectiveHamiltonian hH))
  {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀b : Bornology.IsBounded (Set.range u₀)) {K : NNReal}
  (hu₀L : LipschitzWith K u₀)
  (hchar :
    ∃ C,
      ∀ (p : EuclideanSpace ℝ (Fin n)),
        ‖p‖ ≤ ↑K →
          ∃ v x ξ,
            Continuous v ∧
              AnalysisBase.Domains.IsPeriodic v ∧
                PDEBase.HamiltonJacobi.IsCellSolution H p
                    (PDEBase.HamiltonJacobi.effectiveHamiltonian hH p) v ∧
                  PDEBase.HamiltonJacobi.IsBackwardCharacteristic H p
                      (PDEBase.HamiltonJacobi.effectiveHamiltonian hH p) v x ξ ∧
                    ∀ s < 0,
                      ‖s⁻¹ • (ξ s - ξ 0) -
                            gradient (PDEBase.HamiltonJacobi.effectiveHamiltonian hH) p‖ ≤
                        C / -s)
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
  (hu_strip : PDEBase.HamiltonJacobi.IsBoundedLipschitzOnStrips u) :
  ∃ C',
    ∀ (ε : ℝ),
      0 < ε → ∀ (t : ℝ), 0 ≤ t → ∀ (x : EuclideanSpace ℝ (Fin n)), uE ε (t, x) ≤ u (t, x) + C' * ε
```

**Proof record:** [[Optimal-Rate-From-Characteristics.proof]]

## Lean dependencies

- [[Backward-Characteristic]]
- [[Bounded-Lipschitz-On-Strips]]
- [[Cell-Solution]]
- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Smooth-Periodic-Function]]
- [[Tonelli-Hamiltonian]]
- [[Viscosity-Solution]]
<!-- generated:end -->
