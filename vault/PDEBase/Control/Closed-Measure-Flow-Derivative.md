---
type: "theorem"
title: "Closed measures: the derivative at 0 of integrals along the flow vanishes"
summary: "For a periodic Tonelli Lagrangian, a closed probability measure ν on 𝕋ⁿ × ℝⁿ and a C¹ periodic f, t ↦ ∫ f(π Φ_t(x, v)) dν has derivative 0 at t = 0 (Lemma 7.20, corrected: the book claims the function is constant, which is false)."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "measure-theory"]
aliases: ["Lemma 7.20 of Tran, corrected", "lem: f invariant"]
lean: ["PDEBase.Control.hasDerivAt_integral_flow_closedMeasure"]
challenge: "Challenges.PDEBase.Control.MatherMeasures"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-LEM-7-20-DERIVATIVE"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]), let $\Phi$ be the [[Euler-Lagrange-Flow]] of $L$, let $\nu$ be a probability measure on $\mathbb{T}^n \times \mathbb{R}^n$ ([[Torus-Phase-Space]]) that is a [[Closed-Measure]], and let $f : \mathbb{R}^n \to \mathbb{R}$ be continuously differentiable and $\mathbb{Z}^n$-periodic ([[Smooth-Periodic-Function]]). For $t \in \mathbb{R}$ let
$$
F(t) = \int f(\pi \Phi_t(x, v)) \, d\nu(q, v),
$$
where $(x, v)$ is the lift of $(q, v)$ and $\pi \Phi_t(x, v)$ is the position component of $\Phi_t(x, v)$. Then $F$ is differentiable at $t = 0$ and $F'(0) = 0$.

## Why it matters

It is the true content of the book's Lemma 7.20, which claims more and is false as printed. The vanishing of the derivative at $0$ is the infinitesimal form of invariance that a closed measure has, and it is all that the book's proof shows.

## Proof idea

$\frac{d}{dt} f(x(t)) = Df(x(t)) \cdot x'(t)$, which is $Df(x) \cdot v$ at $t = 0$. The difference quotients $(f(x(t)) - f(x))/t$ for $\lvert t\rvert \le 1$ are bounded by $\lVert Df\rVert_\infty \sup_{\lvert s\rvert \le 1} \lvert x'(s)\rvert$; conservation of energy and the quadratic bounds on $H$ give $\lvert x'(s)\rvert \le C(1 + \lvert v\rvert)$, which is $\nu$-integrable because a closed measure has integrable speed. Dominated convergence gives $F'(0) = \int Df(x) \cdot v \, d\nu = 0$.

## Fidelity

1. Tran (2021), Lemma 7.20, label `lem: f invariant`, `chapter-weakkam.tex`, lines 773–780; proof lines 783–790. The finding `TRAN-LEM-7-20-CONSTANT` in `paper_registry/Tran2021.toml`, and owner's decision 5 of 13 December 2026.
2. Differences from the book:
   - **The form stated.** The book's lemma says that $F$ is constant, and its proof computes $F'(0)$. This note states what the proof gives, since $F$ need not be constant: for $n = 1$, $L(x, v) = \frac12 v^2 + \cos 2\pi x$, $\nu = \delta_{(1/4, 0)}$ (closed, since $v = 0$) and $f(x) = \cos 2\pi x$, one has $F''(0) = 4\pi^2 \ne 0$.
   - No bound on the support of $\nu$ is assumed: the integrability of $\lvert v\rvert$ in [[Closed-Measure]] suffices for the domination. The proposal suggested a bounded-velocity hypothesis; it is not needed, so it is left out and the statement is stronger.
   - $\pi$ is read in the lift; $f$ is periodic, so the lift does not matter. The book assumes `eq: H weak KAM` of $H$ and derives the Tonelli conditions of $L$ (lines 17–31); the library assumes them of $L$ ([[Periodic-Tonelli-Lagrangian]]), with $H$ defined from $L$.
3. Vacuity check: in the counterexample above the hypotheses hold and $F'(0) = 0$ while $F$ is not constant, so the corrected statement is strictly weaker than the printed one and not trivial: for a non-closed measure such as $\delta_{(0, 1)}$ and $f(x) = \sin 2\pi x$, $F'(0) = 2\pi$.
4. Misprints: row 78 of `paper_registry/misprints/Tran2021.md` (unbalanced parenthesis in $f(\pi(\Phi_t(x, v))$, line 778). The statement-level error is the finding, not a misprint.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.MatherMeasures`

**Lean:** `PDEBase.Control.hasDerivAt_integral_flow_closedMeasure`, in `PDEBase.Control.MatherMeasures`

```lean
PDEBase.Control.hasDerivAt_integral_flow_closedMeasure {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ)
  {ν : MeasureTheory.ProbabilityMeasure (PDEBase.Control.TorusPhase n)}
  (hν : PDEBase.Control.IsClosedMeasure ↑ν) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
  (hf_per : AnalysisBase.Domains.IsPeriodic f) :
  HasDerivAt
    (fun t =>
      ∫ (q : PDEBase.Control.TorusPhase n),
        f (PDEBase.Control.eulerLagrangeFlow L t (PDEBase.Control.torusPhaseLift n q)).1 ∂↑ν)
    0 0
```

**Proof record:** [[Closed-Measure-Flow-Derivative.proof]]

## Lean dependencies

- [[Closed-Measure]]
- [[Euler-Lagrange-Flow]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Smooth-Periodic-Function]]
- [[Torus-Phase-Space]]
<!-- generated:end -->
