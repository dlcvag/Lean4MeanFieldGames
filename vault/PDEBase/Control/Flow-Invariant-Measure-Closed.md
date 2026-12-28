---
type: "theorem"
title: "Flow-invariant measures with integrable speed are closed"
summary: "For a periodic Tonelli Lagrangian, a flow-invariant probability measure on 𝕋ⁿ × ℝⁿ whose speed |v| is integrable is closed (Lemma 7.17, with the integrability the proof needs)."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "measure-theory"]
aliases: ["Lemma 7.17 of Tran"]
lean: ["PDEBase.Control.isClosedMeasure_of_isFlowInvariant"]
challenge: "Challenges.PDEBase.Control.MatherMeasures"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-LEM-7-17-INVARIANT-CLOSED"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]), and let $\mu$ be a probability measure on $\mathbb{T}^n \times \mathbb{R}^n$ ([[Torus-Phase-Space]]) that is a [[Flow-Invariant-Measure]] for $L$ and has $\int \lvert v\rvert \, d\mu(q, v) < \infty$. Then $\mu$ is a [[Closed-Measure]].

## Why it matters

It shows that Mañé's class of closed measures contains the invariant ones that matter (those of finite action, hence of integrable speed), so the relaxed problem has value at most that of Mather's ([[Mather-Minimization-Closed-Measures]]).

## Proof idea

For a $C^1$ periodic $\varphi$, invariance gives that $t \mapsto \int \varphi(\pi \Phi_t) \, d\mu$ is constant. Its derivative at $0$ is $\int v \cdot D\varphi(x) \, d\mu$: the difference quotients $(\varphi(x(t)) - \varphi(x))/t$ are bounded by $\lVert D\varphi\rVert_\infty \sup_{\lvert s\rvert \le 1} \lvert x'(s)\rvert$, which conservation of energy bounds by $C(1 + \lvert v\rvert)$, an integrable function, so dominated convergence applies.

## Fidelity

1. Tran (2021), Lemma 7.17, `chapter-weakkam.tex`, lines 665–668; proof lines 671–688.
2. Differences from the book:
   - **Added hypothesis**: $\int \lvert v\rvert \, d\mu < \infty$. The book's proof differentiates $\int \varphi(\pi \Phi_t)\, d\mu$ under the integral, which needs it, and the conclusion asks that $\int v \cdot D\varphi \, d\mu$ exist. An invariant probability measure need not have it: for $L(x, v) = \frac12\lvert v\rvert^2$, Lebesgue measure on $\mathbb{T}^1$ times $\rho(v)\, dv$ is invariant for every probability density $\rho$, including one with $\int \lvert v\rvert \rho = \infty$. The hypothesis is also part of [[Closed-Measure]] (owner's decision 3 of 13 December 2026), and every measure of finite action satisfies it. Recorded as the finding `TRAN-LEM-7-17-INTEGRABILITY` in `paper_registry/Tran2021.toml`.
   - The book assumes `eq: H weak KAM` of $H$ and derives the Tonelli conditions of $L$ (lines 17–31); the library assumes them of $L$ ([[Periodic-Tonelli-Lagrangian]]), with $H$ defined from $L$.
3. Vacuity check: for $L(x, v) = \frac12\lvert v - V\rvert^2$, Lebesgue measure times $\delta_V$ satisfies the hypotheses, and the conclusion is $\int V \cdot D\varphi = 0$, a genuine identity for periodic $\varphi$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.MatherMeasures`

**Lean:** `PDEBase.Control.isClosedMeasure_of_isFlowInvariant`, in `PDEBase.Control.MatherMeasures`

```lean
PDEBase.Control.isClosedMeasure_of_isFlowInvariant {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ)
  {μ : MeasureTheory.ProbabilityMeasure (PDEBase.Control.TorusPhase n)}
  (hμ : PDEBase.Control.IsFlowInvariant L ↑μ) (hv : MeasureTheory.Integrable (fun q => ‖q.2‖) ↑μ) :
  PDEBase.Control.IsClosedMeasure ↑μ
```

**Proof record:** [[Flow-Invariant-Measure-Closed.proof]]

## Lean dependencies

- [[Closed-Measure]]
- [[Flow-Invariant-Measure]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Torus-Phase-Space]]
<!-- generated:end -->
