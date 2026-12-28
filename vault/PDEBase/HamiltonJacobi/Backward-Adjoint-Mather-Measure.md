---
type: "theorem"
title: "Mather measures from the regularized Cauchy problem and its backward adjoint kernels"
summary: "For a periodic Tonelli Lagrangian with H̄(0) = 0 and a cell solution u, the solutions w^ε of the regularized Cauchy problem started at the mollified u and the backward adjoint kernels σ^ε with terminal value δ_{x₀} define measures μ^ε on 𝕋ⁿ × ℝⁿ; if μ^ε converges narrowly to μ along ε_j → 0, the measure ν with ∫ ψ(x, p) dμ = ∫ ψ(x, D_vL(x, v)) dν is a Mather measure."
tags: ["pde", "hamilton-jacobi", "parabolic", "weak-kam", "mather-theory", "measure-theory"]
aliases: ["Theorem 7.29 of Tran"]
lean: ["PDEBase.HamiltonJacobi.isMatherMeasure_of_backwardAdjoint"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscousAdjointMather"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-7-29-BACKWARD-MATHER"
authored_by: ["claude"]
---

## Statement

Let $L$ be a [[Periodic-Tonelli-Lagrangian]] with Hamiltonian $H$ ([[Tonelli-Legendre-Hamiltonian]]) such that $\Phi(x, p) = \frac12 H(x, p)^2 + D_xH(x, p)\cdot p$ tends to $+\infty$ as $\lvert p\rvert \to \infty$, uniformly in $x$ ([[Bernstein-Coercivity]]), let $u$ be continuous, $\mathbb{Z}^n$-periodic ([[Smooth-Periodic-Function]]) and a [[Cell-Solution]] of $H(x, Du) = 0$, let $\rho$ be a [[Standard-Mollifier]], let $x_0 \in \mathbb{R}^n$, and let $\varepsilon_j > 0$ with $\varepsilon_j \to 0$. For each $j$ let $w_j$ be a [[Regularized-Cauchy-Solution]] of $\varepsilon_j w_t + H(x, Dw) = \varepsilon_j^4 \Delta w$ with $w(\cdot, 0) = u^{\varepsilon_j^4}$ (the [[Mollifier-Regularization]] of $u$ by $\rho$ at scale $\varepsilon_j^4$), let $\sigma_j$ be a [[Backward-Adjoint-Kernel]] of $w_j$ with terminal value $\delta_{x_0}$, and let $\mu_j$ be a probability measure on $\mathbb{T}^n \times \mathbb{R}^n$ ([[Torus-Phase-Space]]) with
$$
\int \psi \, d\mu_j = \int_0^1 \int_{(0,1]^n} \psi\big([x], Dw_j(x, t)\big)\, \sigma_j(x, t)\, dx\, dt
$$
for every bounded continuous $\psi$, where $[x]$ is the class of $x$ in the torus and $(0,1]^n$ the unit cell ([[Torus-Measure]]). Suppose $\mu_j \to \mu$ narrowly, and let $\nu$ be a probability measure on $\mathbb{T}^n \times \mathbb{R}^n$ with
$$
\int \psi(q, p)\, d\mu(q, p) = \int \psi\big(q, D_vL(x_q, v)\big)\, d\nu(q, v)
$$
for every bounded continuous $\psi$, where $x_q$ is the representative of $q$ in the unit cell and $D_vL$ is the velocity gradient of $L$ ([[Lagrangian-Gradients]]). Then $\nu$ is a [[Mather-Measure]] of $L$.

## Why it matters

It is the time-dependent version of [[Viscous-Adjoint-Mather-Measure]]: Mather measures appear as limits of the adjoint kernels of the regularized evolution, which stays close to the cell solution $u$. This is the construction that Theorem 7.30 ([[Mather-Measure-Comparison]]) uses to compare two cell solutions.

## Proof idea

Test the weak form of the adjoint equation against $\phi(x)$: $\varepsilon_j \int \phi\,\sigma_j(\cdot, 0) - \varepsilon_j \phi(x_0) + \int_0^1\!\int D_pH(x, Dw_j)\cdot D\phi\,\sigma_j = \varepsilon_j^4 \int_0^1\!\int \Delta\phi\,\sigma_j$. The gradient bound ([[Regularized-Cauchy-Gradient-Bound]]) keeps the supports in a fixed compact set, so in the limit $\int v\cdot D\phi\, d\nu = 0$ and $\nu$ is closed. Pair the equation for $w_j$ with $\sigma_j$ and the adjoint equation with $w_j$: $\varepsilon_j w_j(x_0, 1) - \varepsilon_j \int w_j(\cdot, 0)\sigma_j(\cdot, 0) = \int_0^1\!\int (D_pH\cdot Dw_j - H)\sigma_j$, and the left side tends to $0$, so $\int L\, d\nu = 0 = -\overline{H}(0)$. Then [[Closed-Minimizing-Is-Mather]] (Theorem 7.19) concludes. Mass $1$ of $\mu_j$ is [[Backward-Adjoint-Kernel-Mass]].

## Fidelity

1. Tran (2021), Theorem 7.29, label `thm: PDE to have Mather measure 2`, `chapter-weakkam.tex`, lines 1385–1390; the construction of $\mu^\varepsilon$, $\mu$ and $\nu$ is in lines 1365–1384, the proof in lines 1392–1418. The proposal `docs/proposals/TRAN-CH7-STATEMENTS.md`, section 1.9 and the sketch of 7.29.
2. Differences from the book:
   - The book's construction becomes hypotheses, as in [[Viscous-Adjoint-Mather-Measure]]: each ingredient is given with the property that characterizes it, and the subsequence along which $\mu^\varepsilon$ converges is a sequence that converges. Convergence is narrow convergence.
   - The normalization $\overline{H}(0) = 0$ is the hypothesis that $u$ is a continuous periodic solution of the cell problem at level $0$, which forces $\overline{H}(0) = 0$ (the owner's decision 2). The book's $u$ is the cell solution that its section fixes (line 1166) and mollifies (lines 1176–1178); it is named here.
   - The solution class of $w_j$ and the mollification are those of Lemmas 7.25, 7.26 and 7.28 ([[Regularized-Cauchy-Gradient-Bound]], [[Regularized-Cauchy-Closeness]], [[Backward-Adjoint-Kernel-Mass]]). The point $x_0$ is fixed but arbitrary, as in the book.
   - $\varepsilon_j > 0$ only; Lemmas 7.25 and 7.26 are stated for $\varepsilon \in (0, 1)$, which holds for all large $j$.
   - Measures live on $\mathbb{T}^n \times \mathbb{R}^n$ (the owner's decision 1), and the hypotheses are made on $L$, not on $H$.
   - Added hypothesis: $\Phi(x, p) = \frac12 H(x, p)^2 + D_xH(x, p)\cdot p$ is coercive in $p$, uniformly in $x$ ([[Bernstein-Coercivity]], the Lean predicate `PDEBase.Parabolic.IsCoercivePhi`). It is not among Chapter 7's standing assumptions `eq: H weak KAM` and `eq: L weak KAM` (lines 17–31), and they do not imply it, since they bound no derivative of $D_xH$ in $p$. It is Chapter 1's hypothesis `Lec7-coercivity of H` (`chapter1-HJ.tex`, line 1290), the one Theorem 1.25 states, and it is added by the owner's decision of 15 December 2026, which confirmed finding `TRAN-BERNSTEIN-PHI-COERCIVE` (`docs/SPEC_CHANGES.md`). The book's proof uses it directly: the support bound of $\mu^\varepsilon$ ("by a priori estimates", line 1376) is Lemma 7.25 ([[Regularized-Cauchy-Gradient-Bound]]), which lets integrands unbounded in $p$ pass to the narrow limit, and $\varepsilon w^\varepsilon(x_0, 1) \to 0$ uses the closeness of Lemma 7.26 ([[Regularized-Cauchy-Closeness]]). $D_xH$ is the derivative of $(x, p) \mapsto H(x, p)$, which exists for the Hamiltonian of a periodic Tonelli Lagrangian (the library's `hasFDerivAt_hamOfTonelli`), so the condition does not rest on Lean's value $0$ for a derivative that does not exist.
3. Vacuity check: every hypothesis can hold. $u^{\varepsilon^4}$ is smooth, periodic and Lipschitz, so $w_j$ exists ([[Regularized-Cauchy-Existence]]) and has a backward adjoint kernel ([[Backward-Adjoint-Kernel-Existence]]); by [[Backward-Adjoint-Kernel-Mass]] the image of $\sigma_j\,dx\,dt$ on the cell times $(0, 1)$ under $(x, t) \mapsto ([x], Dw_j(x, t))$ is a probability measure $\mu_j$; the gradient bound makes the family tight, so a subsequence converges narrowly; $\nu$ is the image of $\mu$ under the inverse Legendre map. For $L(x, v) = \frac12\lvert v\rvert^2$ and $u = 0$: $w_j = 0$, $\sigma_j$ is the backward heat kernel from $x_0$, $\mu_j = m_j\otimes\delta_0$ with $m_j$ its time average on the torus, every narrow limit is $\mu = m\otimes\delta_0$, and $\nu = m\otimes\delta_0$ is invariant (every point $(x, 0)$ is fixed by the flow) with $\int L\,d\nu = 0$, a Mather measure. The added coercivity holds here, and for every mechanical Hamiltonian: for $L(x, v) = \frac12\lvert v\rvert^2 - V(x)$ with $V$ periodic and $C^2$, a periodic Tonelli Lagrangian with $\theta = 1$, $H(x, p) = \frac12\lvert p\rvert^2 + V(x)$ and $\Phi(x, p) = \frac12\big(\frac12\lvert p\rvert^2 + V(x)\big)^2 + DV(x)\cdot p$; with $M_0 = \max\lvert V\rvert$ and $M_1 = \max\lvert DV\rvert$, $\frac12\lvert p\rvert^2 + V(x) \ge \frac14\lvert p\rvert^2$ when $\lvert p\rvert^2 \ge 4M_0$, so $\Phi(x, p) \ge \frac1{32}\lvert p\rvert^4 - M_1\lvert p\rvert$, which tends to $+\infty$ uniformly in $x$. For $L(x, v) = \frac12\lvert v\rvert^2$, $\Phi(x, p) = \frac18\lvert p\rvert^4$.
4. Misprints: row 72 of `paper_registry/misprints/Tran2021.md`. The book defines $\mu^\varepsilon$ with $\psi(x, Du^\varepsilon)$ (line 1372), where there is no $u^\varepsilon$ in this section and the proof (lines 1408–1418) uses $Dw^\varepsilon(x, t)$; the statement uses $Dw_j(x, t)$.

<!-- generated:start -->
## Formal status

**Label:** Queued
**Evidence:** stated. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscousAdjointMather`

**Lean:** `PDEBase.HamiltonJacobi.isMatherMeasure_of_backwardAdjoint`, in `Challenges.PDEBase.HamiltonJacobi.ViscousAdjointMather`

```lean
PDEBase.HamiltonJacobi.isMatherMeasure_of_backwardAdjoint {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ)
  (hΦ : PDEBase.Parabolic.IsCoercivePhi (PDEBase.Control.hamOfTonelli L))
  {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : Continuous u)
  (hu_per : AnalysisBase.Domains.IsPeriodic u)
  (hu : PDEBase.HamiltonJacobi.IsCellSolution (PDEBase.Control.hamOfTonelli L) 0 0 u)
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : PDEBase.HamiltonJacobi.IsStandardMollifier ρ)
  (x₀ : EuclideanSpace ℝ (Fin n)) (ε : ℕ → ℝ) (hε : ∀ (j : ℕ), 0 < ε j)
  (hε0 : Filter.Tendsto ε Filter.atTop (nhds 0)) (wε σε : ℕ → EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
  (hw :
    ∀ (j : ℕ),
      PDEBase.HamiltonJacobi.IsRegularizedCauchySolution (PDEBase.Control.hamOfTonelli L) (ε j)
        (PDEBase.HamiltonJacobi.mollify ρ (ε j ^ 4) u) (wε j))
  (hσ :
    ∀ (j : ℕ),
      PDEBase.HamiltonJacobi.IsBackwardAdjointKernel (PDEBase.Control.hamOfTonelli L) (ε j) (wε j)
        x₀ (σε j))
  (με : ℕ → MeasureTheory.ProbabilityMeasure (PDEBase.Control.TorusPhase n))
  (hμε :
    ∀ (j : ℕ) (ψ : BoundedContinuousFunction (PDEBase.Control.TorusPhase n) ℝ),
      ∫ (q : PDEBase.Control.TorusPhase n), ψ q ∂↑(με j) =
        ∫ (t : ℝ) in 0..1,
          ∫ (x : EuclideanSpace ℝ (Fin n)) in AnalysisBase.Domains.euclideanCell n,
            ψ (AnalysisBase.Domains.torusQuotient n x, gradient (fun y => wε j (y, t)) x) *
              σε j (x, t))
  (μ : MeasureTheory.ProbabilityMeasure (PDEBase.Control.TorusPhase n))
  (hlim : Filter.Tendsto με Filter.atTop (nhds μ))
  (ν : MeasureTheory.ProbabilityMeasure (PDEBase.Control.TorusPhase n))
  (hν :
    ∀ (ψ : BoundedContinuousFunction (PDEBase.Control.TorusPhase n) ℝ),
      ∫ (q : PDEBase.Control.TorusPhase n), ψ q ∂↑μ =
        ∫ (q : PDEBase.Control.TorusPhase n),
          ψ (q.1, PDEBase.Control.DvL L (AnalysisBase.Domains.torusSection n q.1) q.2) ∂↑ν) :
  PDEBase.Control.IsMatherMeasure L ν
```

## Lean dependencies

- [[Backward-Adjoint-Kernel]]
- [[Bernstein-Coercivity]]
- [[Cell-Solution]]
- [[Lagrangian-Gradients]]
- [[Mather-Measure]]
- [[Mollifier-Regularization]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Regularized-Cauchy-Solution]]
- [[Smooth-Periodic-Function]]
- [[Standard-Mollifier]]
- [[Tonelli-Legendre-Hamiltonian]]
- [[Torus-Measure]]
- [[Torus-Phase-Space]]
<!-- generated:end -->
