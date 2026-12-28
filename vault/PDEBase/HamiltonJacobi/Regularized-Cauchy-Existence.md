---
type: "theorem"
title: "Existence and uniqueness for the regularized Cauchy problem"
summary: "For a periodic Tonelli Lagrangian, ε > 0 and Lipschitz periodic data g, ε w_t + H(x, Dw) = ε⁴ Δw with w(·, 0) = g has a classical periodic solution, unique on ℝ^n × [0, 1]."
tags: ["pde", "hamilton-jacobi", "parabolic", "weak-kam", "project-lemma"]
aliases: ["Remark 7.27 of Tran"]
lean: ["PDEBase.HamiltonJacobi.existsUnique_regularizedCauchySolution"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-REGULARIZED-CAUCHY-EXISTENCE"
authored_by: ["claude"]
---

## Statement

Let $L$ be a [[Periodic-Tonelli-Lagrangian]] with Hamiltonian $H$ ([[Tonelli-Legendre-Hamiltonian]]) such that $\Phi(x, p) = \frac12 H(x, p)^2 + D_xH(x, p)\cdot p$ tends to $+\infty$ as $\lvert p\rvert \to \infty$, uniformly in $x$ ([[Bernstein-Coercivity]]), let $\varepsilon > 0$, and let $g : \mathbb{R}^n \to \mathbb{R}$ be Lipschitz and $\mathbb{Z}^n$-periodic ([[Smooth-Periodic-Function]]). Then there is a function $w$ that is a [[Regularized-Cauchy-Solution]] of $\varepsilon w_t + H(x, Dw) = \varepsilon^4\Delta w$ with $w(\cdot, 0) = g$, and every other such solution $w'$ satisfies $w'(x, t) = w(x, t)$ for all $x \in \mathbb{R}^n$ and $t \in [0, 1]$.

## Why it matters

The solutions $w^\varepsilon$ of `eq:C1` (datum $u^{\varepsilon^4}$, [[Mollifier-Regularization]]) and $\phi^\varepsilon$ of `eq:C2` (datum $u$) are the objects of Lemmas 7.25 and 7.26 ([[Regularized-Cauchy-Gradient-Bound]], [[Regularized-Cauchy-Closeness]]) and the drift of the [[Backward-Adjoint-Kernel]]; without existence those statements would be vacuous. Both data are Lipschitz and periodic when $u$ is a continuous periodic cell solution.

## Proof idea

Uniqueness is the comparison principle for bounded classical solutions with bounded gradients of a uniformly parabolic equation. Existence: solve on a short interval by a fixed point for the mild (Duhamel) formulation with the heat semigroup of $\varepsilon^3\Delta$, which smooths the Lipschitz datum, and continue to $[0, 1]$ with an a priori gradient bound (Bernstein, as in Lemma 7.25) and the bound on $w$ from comparison with $g \pm Ct/\varepsilon$; periodicity follows from uniqueness. This is the route of the library's Chapter 1 theory of the viscous Cauchy problem.

## Fidelity

1. Tran (2021), `chapter-weakkam.tex`, Remark 7.27, lines 1329–1333, which says that `eq:C1` has the unique smooth solution $w^\varepsilon$ for each $\varepsilon > 0$; the problems are `eq:C1` and `eq:C2`, lines 1186–1201. It is asserted with no proof and no numbered statement, so this note carries the tag `project-lemma`.
2. Differences from the book:
   - The datum is any Lipschitz periodic $g$, which covers both $u^{\varepsilon^4}$ (`eq:C1`) and $u$ (`eq:C2`); a continuous periodic cell solution $u$ is Lipschitz (the library's `exists_lipschitz_of_subsolution`), and so is $u^{\varepsilon^4}$.
   - Uniqueness is on $\mathbb{R}^n \times [0, 1]$, the only times the [[Regularized-Cauchy-Solution]] definition constrains.
   - The solution is classical with bounded gradient, $C^2$ in $x$ and $C^1$ in $t$ on $(0, 1]$; the book says smooth.
   - Added hypothesis: $\Phi(x, p) = \frac12 H(x, p)^2 + D_xH(x, p)\cdot p$ is coercive in $p$, uniformly in $x$ ([[Bernstein-Coercivity]], the Lean predicate `PDEBase.Parabolic.IsCoercivePhi`). It is not among Chapter 7's standing assumptions `eq: H weak KAM` and `eq: L weak KAM` (lines 17–31), and they do not imply it, since they bound no derivative of $D_xH$ in $p$. It is Chapter 1's hypothesis `Lec7-coercivity of H` (`chapter1-HJ.tex`, line 1290), the one Theorem 1.25 states, and it is added by the owner's decision of 15 December 2026, which confirmed finding `TRAN-BERNSTEIN-PHI-COERCIVE` (`docs/SPEC_CHANGES.md`). The existence rests on it: the a priori gradient bound that continues the solution to $[0, 1]$ is a Bernstein bound, as in Chapter 1's Theorem 1.25 and Lemma 7.25, and Remark 7.27 asserts existence on that basis. $D_xH$ is the derivative of $(x, p) \mapsto H(x, p)$, which exists for the Hamiltonian of a periodic Tonelli Lagrangian (the library's `hasFDerivAt_hamOfTonelli`), so the condition does not rest on Lean's value $0$ for a derivative that does not exist.
3. The a priori gradient bound behind existence uses the Bernstein method, under the coercivity added above; uniqueness does not use it.
4. Vacuity check: for $L(x, v) = \lvert v\rvert^2/2$ and $g = 0$, $w = 0$ is the solution; the hypotheses hold. The added coercivity holds here, and for every mechanical Hamiltonian: for $L(x, v) = \frac12\lvert v\rvert^2 - V(x)$ with $V$ periodic and $C^2$, a periodic Tonelli Lagrangian with $\theta = 1$, $H(x, p) = \frac12\lvert p\rvert^2 + V(x)$ and $\Phi(x, p) = \frac12\big(\frac12\lvert p\rvert^2 + V(x)\big)^2 + DV(x)\cdot p$; with $M_0 = \max\lvert V\rvert$ and $M_1 = \max\lvert DV\rvert$, $\frac12\lvert p\rvert^2 + V(x) \ge \frac14\lvert p\rvert^2$ when $\lvert p\rvert^2 \ge 4M_0$, so $\Phi(x, p) \ge \frac1{32}\lvert p\rvert^4 - M_1\lvert p\rvert$, which tends to $+\infty$ uniformly in $x$. For $L(x, v) = \frac12\lvert v\rvert^2$, $\Phi(x, p) = \frac18\lvert p\rvert^4$.
5. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement.

<!-- generated:start -->
## Formal status

**Label:** Queued
**Evidence:** stated. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint`

**Lean:** `PDEBase.HamiltonJacobi.existsUnique_regularizedCauchySolution`, in `Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint`

```lean
PDEBase.HamiltonJacobi.existsUnique_regularizedCauchySolution {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ)
  (hΦ : PDEBase.Parabolic.IsCoercivePhi (PDEBase.Control.hamOfTonelli L)) {ε : ℝ} (hε : 0 < ε)
  {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_lip : ∃ K, LipschitzWith K g)
  (hg_per : AnalysisBase.Domains.IsPeriodic g) :
  ∃ w,
    PDEBase.HamiltonJacobi.IsRegularizedCauchySolution (PDEBase.Control.hamOfTonelli L) ε g w ∧
      ∀ (w' : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
        PDEBase.HamiltonJacobi.IsRegularizedCauchySolution (PDEBase.Control.hamOfTonelli L) ε g w' →
          ∀ (x : EuclideanSpace ℝ (Fin n)), ∀ t ∈ Set.Icc 0 1, w' (x, t) = w (x, t)
```

## Lean dependencies

- [[Bernstein-Coercivity]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Regularized-Cauchy-Solution]]
- [[Smooth-Periodic-Function]]
- [[Tonelli-Legendre-Hamiltonian]]
<!-- generated:end -->
