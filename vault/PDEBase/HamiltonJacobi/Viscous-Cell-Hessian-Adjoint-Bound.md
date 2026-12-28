---
type: "theorem"
title: "L² bound on the Hessian of viscous cell solutions against the adjoint density"
summary: "For a periodic Tonelli Lagrangian there is C such that ∫ |D²u^ε|² σ^ε dx ≤ C for every ε ∈ (0, 1), every classical solution u^ε of the viscous cell problem and its stationary adjoint density σ^ε."
tags: ["pde", "hamilton-jacobi", "weak-kam", "adjoint-method"]
aliases: ["Lemma 7.24 of Tran", "L² Lipschitz graph theorem"]
lean: ["PDEBase.HamiltonJacobi.integral_hessian_sq_mul_adjoint_le"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-LEM-7-24-HESSIAN-ADJOINT"
authored_by: ["claude"]
---

## Statement

Let $L$ be a [[Periodic-Tonelli-Lagrangian]] with Hamiltonian $H$ ([[Tonelli-Legendre-Hamiltonian]]) such that $\Phi(x, p) = \frac12 H(x, p)^2 + D_xH(x, p)\cdot p$ tends to $+\infty$ as $\lvert p\rvert \to \infty$, uniformly in $x$ ([[Bernstein-Coercivity]]). There is a constant $C$ such that for every $\varepsilon \in (0, 1)$, every $c \in \mathbb{R}$, every [[Viscous-Cell-Solution]] $u$ of $H(x, Du) = \varepsilon\Delta u + c$, and every [[Stationary-Adjoint-Density]] $\sigma$ for $H$, $\varepsilon$ and $u$, with $(0,1]^n$ the unit cell of [[Torus-Measure]],
$$
\int_{(0,1]^n} \Big( \sum_{i, j = 1}^n \big(\partial_{ij} u(x)\big)^2 \Big)\, \sigma(x)\,dx \le C .
$$

## Why it matters

It is an $L^2$ form of Mather's Lipschitz graph theorem: on the support of the limit measures, $Du$ behaves as if it were Lipschitz. The constant does not depend on $\varepsilon$, which is what passes to the limit.

## Proof idea

Differentiate the equation twice in $x_i$, use the uniform convexity of $H$ in $p$ to get $\mathcal{L}^\varepsilon[u_{x_ix_i}] + \frac{\theta}{2}\lvert Du_{x_i}\rvert^2 \le C$, multiply by $\sigma$ and integrate: the weak adjoint equation removes the first term. Sum over $i$. The constant uses the bound $\lvert Du^\varepsilon\rvert \le C$ uniform in $\varepsilon$ from the proof of Theorem 7.22.

## Fidelity

1. Tran (2021), Lemma 7.24, `chapter-weakkam.tex`, lines 1117–1123; proof lines 1125–1140.
2. Differences from the book:
   - "$C > 0$ independent of $\varepsilon \in (0, 1)$" is read with $C$ chosen before $\varepsilon$, $u$ and $\sigma$. Since $u$ is determined up to constants and $\sigma$ uniquely ([[Viscous-Cell-Problem-Properties]], [[Stationary-Adjoint-Density-Existence]]), quantifying over all of them is the book's claim for $u^\varepsilon$ and $\sigma^\varepsilon$; $c$ is then forced to be $\overline{H}^\varepsilon(0)$.
   - $\lvert D^2u\rvert^2$ is the sum of the squares of the second partial derivatives in the standard basis (the Frobenius norm).
   - Viscous cell solutions are classical $C^2$ (the owner's decision 7 of 13 December 2026). The book's proof differentiates the equation twice, which uses four derivatives of $u^\varepsilon$; with $H$ only $C^2$, $u^\varepsilon$ is $C^{3,\alpha}$ at best, so the printed argument needs regularization or a weak form. The statement is made with $C^2$ solutions, as the owner decided (decision 7), and the gap is finding `TRAN-LEM-7-24-REGULARITY`. The proof also uses the uniform gradient bound of Theorem 7.22, which needs the coercivity added below.
   - Added hypothesis: $\Phi(x, p) = \frac12 H(x, p)^2 + D_xH(x, p)\cdot p$ is coercive in $p$, uniformly in $x$ ([[Bernstein-Coercivity]], the Lean predicate `PDEBase.Parabolic.IsCoercivePhi`). It is not among Chapter 7's standing assumptions `eq: H weak KAM` and `eq: L weak KAM` (lines 17–31), and they do not imply it, since they bound no derivative of $D_xH$ in $p$. It is Chapter 1's hypothesis `Lec7-coercivity of H` (`chapter1-HJ.tex`, line 1290), the one Theorem 1.25 states, and it is added by the owner's decision of 15 December 2026, which confirmed finding `TRAN-BERNSTEIN-PHI-COERCIVE` (`docs/SPEC_CHANGES.md`). The book's proof needs it: the constant bounds $H_{x_ix_i}$ and $H_{x_ip_k}$ along $Du^\varepsilon$, which uses the gradient bound $\lvert Du^\varepsilon\rvert \le C$, uniform in $\varepsilon$, of the Bernstein step of Theorem 7.22. $D_xH$ is the derivative of $(x, p) \mapsto H(x, p)$, which exists for the Hamiltonian of a periodic Tonelli Lagrangian (the library's `hasFDerivAt_hamOfTonelli`), so the condition does not rest on Lean's value $0$ for a derivative that does not exist.
3. Integrals: for $u$ $C^2$ periodic and $\sigma$ continuous periodic, the integrand is continuous and periodic, so the integral is a true integral.
4. Vacuity check: viscous cell solutions exist for every $\varepsilon > 0$ (part 1 of [[Viscous-Cell-Problem-Properties]]) and so do their densities ([[Stationary-Adjoint-Density-Existence]]), so the bound is about real objects. For $L(x, v) = \lvert v\rvert^2/2$, $u$ is constant and the integral is $0$. The added coercivity holds here, and for every mechanical Hamiltonian: for $L(x, v) = \frac12\lvert v\rvert^2 - V(x)$ with $V$ periodic and $C^2$, a periodic Tonelli Lagrangian with $\theta = 1$, $H(x, p) = \frac12\lvert p\rvert^2 + V(x)$ and $\Phi(x, p) = \frac12\big(\frac12\lvert p\rvert^2 + V(x)\big)^2 + DV(x)\cdot p$; with $M_0 = \max\lvert V\rvert$ and $M_1 = \max\lvert DV\rvert$, $\frac12\lvert p\rvert^2 + V(x) \ge \frac14\lvert p\rvert^2$ when $\lvert p\rvert^2 \ge 4M_0$, so $\Phi(x, p) \ge \frac1{32}\lvert p\rvert^4 - M_1\lvert p\rvert$, which tends to $+\infty$ uniformly in $x$. For $L(x, v) = \frac12\lvert v\rvert^2$, $\Phi(x, p) = \frac18\lvert p\rvert^4$.
5. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement.

<!-- generated:start -->
## Formal status

**Label:** Queued
**Evidence:** stated. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint`

**Lean:** `PDEBase.HamiltonJacobi.integral_hessian_sq_mul_adjoint_le`, in `Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint`

```lean
PDEBase.HamiltonJacobi.integral_hessian_sq_mul_adjoint_le {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ)
  (hΦ : PDEBase.Parabolic.IsCoercivePhi (PDEBase.Control.hamOfTonelli L)) :
  ∃ C,
    ∀ (ε c : ℝ) (u σ : EuclideanSpace ℝ (Fin n) → ℝ),
      ε ∈ Set.Ioo 0 1 →
        PDEBase.HamiltonJacobi.IsViscousCellSolution (PDEBase.Control.hamOfTonelli L) ε c u →
          PDEBase.HamiltonJacobi.IsStationaryAdjointDensity (PDEBase.Control.hamOfTonelli L) ε u σ →
            ∫ (x : EuclideanSpace ℝ (Fin n)) in AnalysisBase.Domains.euclideanCell n,
                (∑ i,
                    ∑ j,
                      ((fderiv ℝ (fderiv ℝ u) x) (EuclideanSpace.single i 1))
                          (EuclideanSpace.single j 1) ^
                        2) *
                  σ x ≤
              C
```

## Lean dependencies

- [[Bernstein-Coercivity]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Stationary-Adjoint-Density]]
- [[Tonelli-Legendre-Hamiltonian]]
- [[Torus-Measure]]
- [[Viscous-Cell-Solution]]
<!-- generated:end -->
