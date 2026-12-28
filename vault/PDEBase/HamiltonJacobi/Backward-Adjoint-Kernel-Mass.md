---
type: "theorem"
title: "The backward adjoint kernel has mass 1 at every time"
summary: "For a periodic Tonelli Lagrangian, ε > 0, a solution w of the regularized Cauchy problem and a backward adjoint kernel σ of eq:sig, ∫ σ(x, t) dx = 1 over the torus for every t ∈ (0, 1)."
tags: ["pde", "hamilton-jacobi", "parabolic", "weak-kam", "adjoint-method"]
aliases: ["Lemma 7.28 of Tran"]
lean: ["PDEBase.HamiltonJacobi.integral_backwardAdjointKernel_eq_one"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-LEM-7-28-KERNEL-MASS"
authored_by: ["claude"]
---

## Statement

Let $L$ be a [[Periodic-Tonelli-Lagrangian]] with Hamiltonian $H$ ([[Tonelli-Legendre-Hamiltonian]]), let $\varepsilon > 0$, let $g : \mathbb{R}^n \to \mathbb{R}$, let $w$ be a [[Regularized-Cauchy-Solution]] of $\varepsilon w_t + H(x, Dw) = \varepsilon^4\Delta w$ with $w(\cdot, 0) = g$, let $x_0 \in \mathbb{R}^n$, and let $\sigma$ be a [[Backward-Adjoint-Kernel]] for $H$, $\varepsilon$, $w$ and $x_0$. Then, with $(0,1]^n$ the unit cell of [[Torus-Measure]],
$$
\int_{(0,1]^n} \sigma(x, t)\,dx = 1 \qquad \text{for every } t \in (0, 1).
$$

## Why it matters

It makes the time averages $\int_0^1\!\int \psi(x, Dw)\,\sigma\,dx\,dt$ probability measures, the measures $\mu^\varepsilon$ whose limits are Mather measures in Theorem 7.29.

## Proof idea

Test the weak equation with functions of $t$ alone, $\varphi(x, t) = \chi(t)$: the spatial terms vanish, and the identity reads $\varepsilon\int_0^1 \chi'(t) m(t)\,dt = \varepsilon\chi(1) - \varepsilon\chi(0)m(0)$ with $m(t) = \int \sigma(x, t)\,dx$. With $\chi = 1$ this gives $m(0) = 1$, and then $\int_0^1 \chi'(m - 1)\,dt = 0$ for all smooth $\chi$, so $m = 1$ almost everywhere, and everywhere on $[0, 1)$ by continuity of $\sigma$ and periodicity. The book integrates the strong equation over $\mathbb{T}^n$ instead.

## Fidelity

1. Tran (2021), Lemma 7.28, `chapter-weakkam.tex`, lines 1350–1355; proof lines 1360–1367.
2. Differences from the book:
   - The book's lemma has no assumption line (the inventory notes it); it is about the $\sigma^\varepsilon$ of `eq:sig` built from the solution $w^\varepsilon$ of `eq:C1`. The statement takes the chapter's standing hypotheses on $L$, $\varepsilon > 0$, a solution $w$ of the regularized Cauchy problem with any datum, and any kernel in the weak class of [[Backward-Adjoint-Kernel]].
   - $\int_{\mathbb{T}^n}$ is the integral over the cell $(0,1]^n$.
3. Integrals: $\sigma(\cdot, t)$ is continuous and periodic for $t \in [0, 1)$, so the integral is a true integral.
4. Vacuity check: kernels exist ([[Backward-Adjoint-Kernel-Existence]]); for $L(x, v) = \lvert v\rvert^2/2$, $w = 0$, the periodized backward heat kernel has mass $1$ at each time.
5. Misprints: row 71 of `paper_registry/misprints/Tran2021.md`: the proof writes $D_pH(x, w^\varepsilon, Dw^\varepsilon)$, with an argument $H$ does not have; the reading $D_pH(x, Dw^\varepsilon)$ of `eq:sig` is used.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint`

**Lean:** `PDEBase.HamiltonJacobi.integral_backwardAdjointKernel_eq_one`, in `PDEBase.HamiltonJacobi.ViscousAdjoint`

```lean
PDEBase.HamiltonJacobi.integral_backwardAdjointKernel_eq_one {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {ε : ℝ} (hε : 0 < ε)
  {g : EuclideanSpace ℝ (Fin n) → ℝ} {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
  (hw : PDEBase.HamiltonJacobi.IsRegularizedCauchySolution (PDEBase.Control.hamOfTonelli L) ε g w)
  {x₀ : EuclideanSpace ℝ (Fin n)} {σ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
  (hσ : PDEBase.HamiltonJacobi.IsBackwardAdjointKernel (PDEBase.Control.hamOfTonelli L) ε w x₀ σ)
  (t : ℝ) :
  t ∈ Set.Ioo 0 1 →
    ∫ (x : EuclideanSpace ℝ (Fin n)) in AnalysisBase.Domains.euclideanCell n, σ (x, t) = 1
```

**Proof record:** [[Backward-Adjoint-Kernel-Mass.proof]]

## Lean dependencies

- [[Backward-Adjoint-Kernel]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Regularized-Cauchy-Solution]]
- [[Tonelli-Legendre-Hamiltonian]]
- [[Torus-Measure]]
<!-- generated:end -->
