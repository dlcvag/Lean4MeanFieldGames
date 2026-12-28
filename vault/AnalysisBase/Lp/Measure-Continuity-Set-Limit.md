---
type: "theorem"
title: "Continuity of a Measure Along a Convergent Sequence of Sets"
summary: "If a sequence of measurable sets has equal liminf and limsup and its union has finite measure, then their measures converge to the measure of the limit set."
tags: ["measure-theory", "continuity-of-measure", "set-limit"]
aliases: ["Measure-Continuity-Set-Limit", "Friedman Corollary 1.2.3"]
lean: ["AnalysisBase.Lp.tendsto_measure_of_liminf_eq_limsup"]
challenge: "Challenges.AnalysisBase.Lp.MeasureComplements"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a measure space and let $(E_n)_{n \in \mathbb{N}}$ be a sequence of measurable subsets of $\alpha$ such that

$$\liminf_{n \to \infty} E_n = \limsup_{n \to \infty} E_n \qquad \text{and} \qquad \mu\!\left(\bigcup_{n=0}^{\infty} E_n\right) < \infty.$$

Then $\mu(E_n) \to \mu\bigl(\limsup_{n \to \infty} E_n\bigr)$ in $[0, \infty]$ as $n \to \infty$.

## Why it matters

Continuity along arbitrary convergent sequences of measurable sets (not only monotone ones) is a convenient tool in measure theory and in establishing vanishing of set integrals over sets converging to a null set.

## Proof idea

The indicator functions $\mathbf{1}_{E_n}$ are measurable, dominated by the integrable indicator $\mathbf{1}_{\bigcup_n E_n}$ (since the union has finite measure), and converge pointwise everywhere to $\mathbf{1}_{\limsup_n E_n}$ because $\liminf_n E_n = \limsup_n E_n$. Applying the Lebesgue dominated convergence theorem for the lower Lebesgue integral yields $\mu(E_n) \to \mu(\limsup_n E_n)$.

## Fidelity

- **Source:** Avner Friedman, *Foundations of Modern Analysis* (Dover, 1982), Chapter 1, Section 1.2, Corollary 1.2.3, printed p. 7.
- **Differences:** Friedman denotes the common set $\liminf_n E_n = \limsup_n E_n$ by $\lim_n E_n$ (p. 2); Lean states the equality `liminf E atTop = limsup E atTop` explicitly and expresses numerical convergence with `Tendsto` in `ℝ≥0∞`, so existence of the limit is part of the conclusion.
- **Vacuity check:** Measurability of each `E n` and finiteness of `μ (⋃ n, E n)` are non-vacuous and necessary (without finiteness, `E n = [n, ∞)` on `ℝ` is a counterexample); since `μ (limsup E atTop) < ∞`, convergence in `ℝ≥0∞` agrees with real convergence.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.MeasureComplements`

**Lean:** `AnalysisBase.Lp.tendsto_measure_of_liminf_eq_limsup`, in `AnalysisBase.Lp.MeasureComplements`

```lean
AnalysisBase.Lp.tendsto_measure_of_liminf_eq_limsup.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {E : ℕ → Set α} (hE : ∀ (n : ℕ), MeasurableSet (E n))
  (hlim : Filter.liminf E Filter.atTop = Filter.limsup E Filter.atTop) (hfin : μ (⋃ n, E n) < ⊤) :
  Filter.Tendsto (fun n => μ (E n)) Filter.atTop (nhds (μ (Filter.limsup E Filter.atTop)))
```

**Proof record:** [[Measure-Continuity-Set-Limit.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
