---
type: "theorem"
title: "Vanishing of Set Integrals Along Sets Converging to a Null Set"
summary: "For any Bochner integrable function into a real Banach space, the set integrals over a sequence of measurable sets converging set-theoretically to a null set tend to zero."
tags: ["measure-theory", "integration", "set-integral"]
aliases: ["Set-Integral-Tendsto-Zero-Of-Set-Limit-Null", "Friedman Corollary 2.8.5"]
lean: ["AnalysisBase.Lp.tendsto_setIntegral_zero_of_liminf_eq_limsup_of_measure_zero"]
challenge: "Challenges.AnalysisBase.Lp.MeasureComplements"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a measure space, let $F$ be a real Banach space, and let $f : \alpha \to F$ be Bochner integrable with respect to $\mu$. Let $(E_n)_{n \in \mathbb{N}}$ be a sequence of measurable subsets of $\alpha$, and let $s \subseteq \alpha$ satisfy

$$\liminf_{n \to \infty} E_n = s, \qquad \limsup_{n \to \infty} E_n = s, \qquad \text{and} \qquad \mu(s) = 0.$$

Then $\int_{E_n} f \, d\mu \to 0$ in $F$ as $n \to \infty$.

## Why it matters

This corollary extends absolute continuity of the indefinite integral to arbitrary sequences of measurable sets shrinking (in the set-theoretic sense) to a null set, even on infinite measure spaces where $\mu(E_n)$ need not tend to zero.

## Proof idea

Define the finite measure $\nu = \mu.\mathrm{withDensity}(\|f\|_e)$, which satisfies $\nu(\alpha) = \int_\alpha \|f\|_e \, d\mu < \infty$ and $\nu(s) = 0$ since $\mu(s) = 0$. Continuity of $\nu$ along convergent sequences of measurable sets (`tendsto_measure_of_liminf_eq_limsup`) gives $\nu(E_n) \to \nu(s) = 0$, and the triangle inequality $\left\|\int_{E_n} f \, d\mu\right\|_e \le \nu(E_n)$ forces $\int_{E_n} f \, d\mu \to 0$.

## Fidelity

- **Source:** Avner Friedman, *Foundations of Modern Analysis* (Dover, 1982), Chapter 2, Section 2.8, Corollary 2.8.5, printed p. 53.
- **Differences:** Friedman states the corollary for real-valued integrable functions; the Lean theorem generalizes the codomain to an arbitrary real Banach space `F` (`[NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]`), which includes `ℝ` and `ℝᵈ`.
- **Vacuity check:** `[CompleteSpace F]` and `Integrable f μ` ensure that every Bochner set integral `∫ x in E n, f x ∂μ` is genuine and non-vacuous; no finiteness hypothesis on `μ` is needed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.MeasureComplements`

**Lean:** `AnalysisBase.Lp.tendsto_setIntegral_zero_of_liminf_eq_limsup_of_measure_zero`, in `AnalysisBase.Lp.MeasureComplements`

```lean
AnalysisBase.Lp.tendsto_setIntegral_zero_of_liminf_eq_limsup_of_measure_zero.{u_1, u_2}
  {α : Type u_1} [MeasurableSpace α] {μ : MeasureTheory.Measure α} {F : Type u_2}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : α → F}
  (hf : MeasureTheory.Integrable f μ) {E : ℕ → Set α} (hE : ∀ (n : ℕ), MeasurableSet (E n))
  {s : Set α} (hliminf : Filter.liminf E Filter.atTop = s)
  (hlimsup : Filter.limsup E Filter.atTop = s) (hs : μ s = 0) :
  Filter.Tendsto (fun n => ∫ (x : α) in E n, f x ∂μ) Filter.atTop (nhds 0)
```

**Proof record:** [[Set-Integral-Tendsto-Zero-Of-Set-Limit-Null.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
