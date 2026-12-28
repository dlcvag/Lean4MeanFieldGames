---
type: "theorem"
title: "Mather measures from the viscous cell problem and its stationary adjoint densities"
summary: "For a periodic Tonelli Lagrangian, solutions u^ε of the viscous cell problem and their stationary adjoint densities σ^ε define measures μ^ε on 𝕋ⁿ × ℝⁿ; if μ^ε converges narrowly to μ along ε_k → 0, the measure ν with ∫ ψ(x, p) dμ = ∫ ψ(x, D_vL(x, v)) dν is a Mather measure."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "measure-theory"]
aliases: ["Theorem 7.23 of Tran"]
lean: ["PDEBase.HamiltonJacobi.isMatherMeasure_of_viscousAdjoint"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscousAdjointMather"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-7-23-VISCOUS-MATHER"
authored_by: ["claude"]
---

## Statement

Let $L$ be a [[Periodic-Tonelli-Lagrangian]] with Hamiltonian $H$ ([[Tonelli-Legendre-Hamiltonian]]) such that $\Phi(x, p) = \frac12 H(x, p)^2 + D_xH(x, p)\cdot p$ tends to $+\infty$ as $\lvert p\rvert \to \infty$, uniformly in $x$ ([[Bernstein-Coercivity]]), and let $\varepsilon_k > 0$ with $\varepsilon_k \to 0$. For each $k$ let $u_k$ be a [[Viscous-Cell-Solution]] of $H(x, Du) = \varepsilon_k \Delta u + c_k$, let $\sigma_k$ be a [[Stationary-Adjoint-Density]] of $u_k$, and let $\mu_k$ be a probability measure on $\mathbb{T}^n \times \mathbb{R}^n$ ([[Torus-Phase-Space]]) with
$$
\int \psi \, d\mu_k = \int_{(0,1]^n} \psi\big([x], Du_k(x)\big)\, \sigma_k(x)\, dx
$$
for every bounded continuous $\psi$, where $[x]$ is the class of $x$ in the torus and $(0,1]^n$ the unit cell ([[Torus-Measure]]). Suppose $\mu_k \to \mu$ narrowly, and let $\nu$ be a probability measure on $\mathbb{T}^n \times \mathbb{R}^n$ with
$$
\int \psi(q, p)\, d\mu(q, p) = \int \psi\big(q, D_vL(x_q, v)\big)\, d\nu(q, v)
$$
for every bounded continuous $\psi$, where $x_q$ is the representative of $q$ in the unit cell ([[Smooth-Periodic-Function]]) and $D_vL$ is the velocity gradient of $L$ ([[Lagrangian-Gradients]]). Then $\nu$ is a [[Mather-Measure]] of $L$.

## Why it matters

It produces Mather measures from a PDE: the adjoint density of the linearized viscous cell problem, read on the graph of $Du^\varepsilon$, converges to a measure in phase space whose Legendre image is minimizing. It is the first of the book's two constructions by the nonlinear adjoint method.

## Proof idea

Testing the adjoint equation against $\phi$ gives $\int (D_pH(x, Du_k)\cdot D\phi - \varepsilon_k \Delta\phi)\sigma_k = 0$; the gradient bound of Theorem 7.22 keeps the supports in a fixed compact set, so in the limit $\int v\cdot D\phi\, d\nu = 0$ and $\nu$ is closed. Testing it against $u_k$ and using the equation gives $\int (D_pH\cdot Du_k - H)\sigma_k = -c_k$, and $c_k \to \overline{H}(0)$ ([[Viscous-Cell-Problem-Properties]]), so $\int L\, d\nu = -\overline{H}(0)$; then [[Closed-Minimizing-Is-Mather]] (Theorem 7.19) says $\nu$ is a Mather measure.

## Fidelity

1. Tran (2021), Theorem 7.23, label `thm: PDE to have Mather measure 1`, `chapter-weakkam.tex`, lines 1068–1072; the construction of $\sigma^\varepsilon$, $\mu^\varepsilon$, $\mu$ and $\nu$ is in lines 1037–1066, the proof in lines 1074–1110. The proposal `docs/proposals/TRAN-CH7-STATEMENTS.md`, section 1.9 and the sketch of 7.23.
2. Differences from the book:
   - The book's "procedure above" becomes hypotheses: each ingredient ($u_k$, $\sigma_k$, $\mu_k$, $\mu$, $\nu$) is given with the property that characterizes it. The book takes a subsequence along which $\mu^\varepsilon$ converges; here the sequence given converges, which is the same statement for every convergent subsequence.
   - The book's "weakly in the sense of measures" is narrow convergence of probability measures, the topology of probability measures in Mathlib.
   - Measures live on $\mathbb{T}^n \times \mathbb{R}^n$ (the owner's decision 1); functions on the torus are periodic functions on $\mathbb{R}^n$ and $\int_{\mathbb{T}^n}$ is the integral over the unit cell. The point $D_vL(x, v)$ is computed at the cell representative of $x$; $L$ is periodic, so the representative does not matter.
   - Viscous cell solutions are classical $C^2$ solutions (the owner's decision 7), and the constants $c_k$ are not tied to $\overline{H}(0)$ in the hypotheses: Theorem 7.22 forces $c_k = \overline{H}^{\varepsilon_k}(0)$, which tends to $\overline{H}(0)$.
   - The hypotheses are made on $L$, not on $H$.
   - Added hypothesis: $\Phi(x, p) = \frac12 H(x, p)^2 + D_xH(x, p)\cdot p$ is coercive in $p$, uniformly in $x$ ([[Bernstein-Coercivity]], the Lean predicate `PDEBase.Parabolic.IsCoercivePhi`). It is not among Chapter 7's standing assumptions `eq: H weak KAM` and `eq: L weak KAM` (lines 17–31), and they do not imply it, since they bound no derivative of $D_xH$ in $p$. It is Chapter 1's hypothesis `Lec7-coercivity of H` (`chapter1-HJ.tex`, line 1290), the one Theorem 1.25 states, and it is added by the owner's decision of 15 December 2026, which confirmed finding `TRAN-BERNSTEIN-PHI-COERCIVE` (`docs/SPEC_CHANGES.md`). The book's proof uses it directly, through Theorem 7.22: the support bound $\operatorname{spt}\mu^\varepsilon \subseteq \mathbb{T}^n \times \overline{B}(0, C)$ (line 1054) comes from the uniform gradient bound, and it is what lets the integrands $D_pH(x, p)\cdot D\phi(x)$ and $D_pH(x, p)\cdot p - H(x, p)$, unbounded in $p$, pass to the narrow limit; the proof also uses $\overline{H}^\varepsilon(0) \to \overline{H}(0)$ (part 3 of [[Viscous-Cell-Problem-Properties]]). A route through a uniform second moment of $\mu^\varepsilon$, from the identity $\int (D_pH\cdot p - H)\,d\mu^\varepsilon = -\overline{H}^\varepsilon(0)$, may avoid it, but it is not the book's. $D_xH$ is the derivative of $(x, p) \mapsto H(x, p)$, which exists for the Hamiltonian of a periodic Tonelli Lagrangian (the library's `hasFDerivAt_hamOfTonelli`), so the condition does not rest on Lean's value $0$ for a derivative that does not exist.
3. Vacuity check: every hypothesis can hold. Classical solutions $u_k$ exist for every $\varepsilon_k > 0$ ([[Viscous-Cell-Problem-Properties]], part (i)) and have adjoint densities ([[Stationary-Adjoint-Density-Existence]]); $\mu_k$ is the image of $\sigma_k\,dx$ on the cell under $x \mapsto ([x], Du_k(x))$, a probability measure; the $\mu_k$ are supported in $\mathbb{T}^n \times \overline{B}(0, C)$, so a subsequence converges narrowly (Prokhorov), and the statement applies to that subsequence; $\nu$ is the image of $\mu$ under the inverse Legendre map $(q, p) \mapsto (q, D_pH(x_q, p))$. For $L(x, v) = \frac12\lvert v\rvert^2$: $u_k = 0$, $c_k = 0$, $\sigma_k = 1$, $\mu_k = \mu = \nu = \mathrm{Leb}\otimes\delta_0$, a Mather measure. The added coercivity holds here, and for every mechanical Hamiltonian: for $L(x, v) = \frac12\lvert v\rvert^2 - V(x)$ with $V$ periodic and $C^2$, a periodic Tonelli Lagrangian with $\theta = 1$, $H(x, p) = \frac12\lvert p\rvert^2 + V(x)$ and $\Phi(x, p) = \frac12\big(\frac12\lvert p\rvert^2 + V(x)\big)^2 + DV(x)\cdot p$; with $M_0 = \max\lvert V\rvert$ and $M_1 = \max\lvert DV\rvert$, $\frac12\lvert p\rvert^2 + V(x) \ge \frac14\lvert p\rvert^2$ when $\lvert p\rvert^2 \ge 4M_0$, so $\Phi(x, p) \ge \frac1{32}\lvert p\rvert^4 - M_1\lvert p\rvert$, which tends to $+\infty$ uniformly in $x$. For $L(x, v) = \frac12\lvert v\rvert^2$, $\Phi(x, p) = \frac18\lvert p\rvert^4$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement.

<!-- generated:start -->
## Formal status

**Label:** Queued
**Evidence:** stated. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscousAdjointMather`

**Lean:** `PDEBase.HamiltonJacobi.isMatherMeasure_of_viscousAdjoint`, in `Challenges.PDEBase.HamiltonJacobi.ViscousAdjointMather`

```lean
PDEBase.HamiltonJacobi.isMatherMeasure_of_viscousAdjoint {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ)
  (hΦ : PDEBase.Parabolic.IsCoercivePhi (PDEBase.Control.hamOfTonelli L)) (ε : ℕ → ℝ)
  (hε : ∀ (k : ℕ), 0 < ε k) (hε0 : Filter.Tendsto ε Filter.atTop (nhds 0)) (cε : ℕ → ℝ)
  (uε σε : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
  (hu :
    ∀ (k : ℕ),
      PDEBase.HamiltonJacobi.IsViscousCellSolution (PDEBase.Control.hamOfTonelli L) (ε k) (cε k)
        (uε k))
  (hσ :
    ∀ (k : ℕ),
      PDEBase.HamiltonJacobi.IsStationaryAdjointDensity (PDEBase.Control.hamOfTonelli L) (ε k)
        (uε k) (σε k))
  (με : ℕ → MeasureTheory.ProbabilityMeasure (PDEBase.Control.TorusPhase n))
  (hμε :
    ∀ (k : ℕ) (ψ : BoundedContinuousFunction (PDEBase.Control.TorusPhase n) ℝ),
      ∫ (q : PDEBase.Control.TorusPhase n), ψ q ∂↑(με k) =
        ∫ (x : EuclideanSpace ℝ (Fin n)) in AnalysisBase.Domains.euclideanCell n,
          ψ (AnalysisBase.Domains.torusQuotient n x, gradient (uε k) x) * σε k x)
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

- [[Bernstein-Coercivity]]
- [[Lagrangian-Gradients]]
- [[Mather-Measure]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Smooth-Periodic-Function]]
- [[Stationary-Adjoint-Density]]
- [[Tonelli-Legendre-Hamiltonian]]
- [[Torus-Measure]]
- [[Torus-Phase-Space]]
- [[Viscous-Cell-Solution]]
<!-- generated:end -->
