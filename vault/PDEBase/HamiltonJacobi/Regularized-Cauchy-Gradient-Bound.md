---
type: "theorem"
title: "Gradient and scaled time-derivative bounds for the regularized Cauchy problem"
summary: "For a periodic Tonelli Lagrangian, a continuous periodic cell solution u and a standard mollifier, there is C with ε|w_t| + |Dw| ≤ C on the torus times (0, 1] for every ε ∈ (0, 1) and the solution w of ε w_t + H(x, Dw) = ε⁴ Δw, w(·, 0) = ρ^{ε⁴} ⋆ u."
tags: ["pde", "hamilton-jacobi", "parabolic", "weak-kam"]
aliases: ["Lemma 7.25 of Tran"]
lean: ["PDEBase.HamiltonJacobi.regularizedCauchy_gradient_bound"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-LEM-7-25-GRADIENT-BOUND"
authored_by: ["claude"]
---

## Statement

Let $L$ be a [[Periodic-Tonelli-Lagrangian]] with Hamiltonian $H$ ([[Tonelli-Legendre-Hamiltonian]]) such that $\Phi(x, p) = \frac12 H(x, p)^2 + D_xH(x, p)\cdot p$ tends to $+\infty$ as $\lvert p\rvert \to \infty$, uniformly in $x$ ([[Bernstein-Coercivity]]), let $c \in \mathbb{R}$, let $u$ be continuous, $\mathbb{Z}^n$-periodic ([[Smooth-Periodic-Function]]) and a [[Cell-Solution]] of $H(x, Du) = c$, and let $\rho$ be a [[Standard-Mollifier]]. There is a constant $C$ such that for every $\varepsilon \in (0, 1)$ and every [[Regularized-Cauchy-Solution]] $w$ of $\varepsilon w_t + H(x, Dw) = \varepsilon^4\Delta w$ with $w(\cdot, 0) = u^{\varepsilon^4}$, the [[Mollifier-Regularization]] of $u$ by $\rho$ at scale $\varepsilon^4$,
$$
\varepsilon\, \lvert w_t(x, t)\rvert + \lvert Dw(x, t)\rvert \le C \qquad \text{for all } x \in \mathbb{R}^n,\ t \in (0, 1],
$$
where $w_t(x, 1)$ is the left derivative.

## Why it matters

The bound is uniform in $\varepsilon$, so the measures built from $Dw^\varepsilon$ and the adjoint kernel have supports in a fixed compact set and are tight; it is the input of [[Regularized-Cauchy-Closeness]] and of Theorem 7.29.

## Proof idea

The time derivative: $g \pm Ct/\varepsilon$, with $g = u^{\varepsilon^4}$, are a sub- and a supersolution, since $\lvert Dg\rvert \le C$ and $\varepsilon^4\lvert D^2g\rvert \le C$; comparison bounds $\lvert w(\cdot, s) - g\rvert \le Cs/\varepsilon$, and comparing $w$ with its time translate gives $\varepsilon\lvert w_t\rvert \le C$. The gradient: the Bernstein method for $\lvert Dw\rvert^2/2$, at an interior maximum, with $\varepsilon < 1/n$.

## Fidelity

1. Tran (2021), Lemma 7.25, label `lem:grad-bound`, `chapter-weakkam.tex`, lines 1216–1222; proof lines 1225–1258.
2. Differences from the book:
   - The book says $C$ is independent of $\varepsilon > 0$; the statement takes $\varepsilon \in (0, 1)$ (the owner's decision 8 of 13 December 2026), since the Bernstein step of the proof uses $\varepsilon < 1/n$ (line 1248) and the lemma is used only as $\varepsilon \to 0$. For $n \ge 2$ the interval $[1/n, 1)$ is still included; there the bound follows from the same argument with constants depending on $n$, or from compactness in $\varepsilon$.
   - The book's $L^\infty(\mathbb{T}^n \times [0, 1])$ norms are suprema over $\mathbb{R}^n \times (0, 1]$; at $t = 0$, $\lvert Dw\rvert = \lvert Du^{\varepsilon^4}\rvert$ is bounded by the Lipschitz constant of $u$, and $w_t$ is not defined there for the classical class.
   - The cell solution $u$ is at a level $c$ with a continuous periodic solution, so $c = \overline{H}(0)$ (the owner's decision 2); the lemma does not need the normalization $\overline{H}(0) = 0$.
   - The hypotheses are made on $L$, not on $H$.
   - Added hypothesis: $\Phi(x, p) = \frac12 H(x, p)^2 + D_xH(x, p)\cdot p$ is coercive in $p$, uniformly in $x$ ([[Bernstein-Coercivity]], the Lean predicate `PDEBase.Parabolic.IsCoercivePhi`). It is not among Chapter 7's standing assumptions `eq: H weak KAM` and `eq: L weak KAM` (lines 17–31), and they do not imply it, since they bound no derivative of $D_xH$ in $p$. It is Chapter 1's hypothesis `Lec7-coercivity of H` (`chapter1-HJ.tex`, line 1290), the one Theorem 1.25 states, and it is added by the owner's decision of 15 December 2026, which confirmed finding `TRAN-BERNSTEIN-PHI-COERCIVE` (`docs/SPEC_CHANGES.md`). The book's proof needs it: the Bernstein step (lines 1255–1258) ends with $\Phi(x_0, Dw^\varepsilon(x_0, t_0)) \le C$ and concludes, "together with `eq: H weak KAM`", that $Dw^\varepsilon$ is bounded. $D_xH$ is the derivative of $(x, p) \mapsto H(x, p)$, which exists for the Hamiltonian of a periodic Tonelli Lagrangian (the library's `hasFDerivAt_hamOfTonelli`), so the condition does not rest on Lean's value $0$ for a derivative that does not exist.
3. The Bernstein step uses the coercivity added above; the bound on $\varepsilon w_t$ uses only comparison.
4. Regularity: the solution class makes $w_t$ (as a derivative within $(0, 1]$) and $Dw$ the true derivatives.
5. Vacuity check: the solutions exist ([[Regularized-Cauchy-Existence]]); for $L(x, v) = \lvert v\rvert^2/2$, $u = 0$, $c = 0$, $w = 0$, and the bound holds with $C = 0$. The added coercivity holds here, and for every mechanical Hamiltonian: for $L(x, v) = \frac12\lvert v\rvert^2 - V(x)$ with $V$ periodic and $C^2$, a periodic Tonelli Lagrangian with $\theta = 1$, $H(x, p) = \frac12\lvert p\rvert^2 + V(x)$ and $\Phi(x, p) = \frac12\big(\frac12\lvert p\rvert^2 + V(x)\big)^2 + DV(x)\cdot p$; with $M_0 = \max\lvert V\rvert$ and $M_1 = \max\lvert DV\rvert$, $\frac12\lvert p\rvert^2 + V(x) \ge \frac14\lvert p\rvert^2$ when $\lvert p\rvert^2 \ge 4M_0$, so $\Phi(x, p) \ge \frac1{32}\lvert p\rvert^4 - M_1\lvert p\rvert$, which tends to $+\infty$ uniformly in $x$. For $L(x, v) = \frac12\lvert v\rvert^2$, $\Phi(x, p) = \frac18\lvert p\rvert^4$.
6. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement.

<!-- generated:start -->
## Formal status

**Label:** Queued
**Evidence:** stated. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint`

**Lean:** `PDEBase.HamiltonJacobi.regularizedCauchy_gradient_bound`, in `Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint`

```lean
PDEBase.HamiltonJacobi.regularizedCauchy_gradient_bound {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ)
  (hΦ : PDEBase.Parabolic.IsCoercivePhi (PDEBase.Control.hamOfTonelli L)) {c : ℝ}
  {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : Continuous u)
  (hu_per : AnalysisBase.Domains.IsPeriodic u)
  (hu : PDEBase.HamiltonJacobi.IsCellSolution (PDEBase.Control.hamOfTonelli L) 0 c u)
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : PDEBase.HamiltonJacobi.IsStandardMollifier ρ) :
  ∃ C,
    ∀ ε ∈ Set.Ioo 0 1,
      ∀ (w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
        PDEBase.HamiltonJacobi.IsRegularizedCauchySolution (PDEBase.Control.hamOfTonelli L) ε
            (PDEBase.HamiltonJacobi.mollify ρ (ε ^ 4) u) w →
          ∀ (x : EuclideanSpace ℝ (Fin n)),
            ∀ t ∈ Set.Ioc 0 1,
              ε * |derivWithin (fun s => w (x, s)) (Set.Ioc 0 1) t| +
                  ‖gradient (fun y => w (y, t)) x‖ ≤
                C
```

## Lean dependencies

- [[Bernstein-Coercivity]]
- [[Cell-Solution]]
- [[Mollifier-Regularization]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Regularized-Cauchy-Solution]]
- [[Smooth-Periodic-Function]]
- [[Standard-Mollifier]]
- [[Tonelli-Legendre-Hamiltonian]]
<!-- generated:end -->
