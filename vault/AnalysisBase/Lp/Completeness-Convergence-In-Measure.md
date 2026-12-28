---
type: "theorem"
title: "Completeness of Convergence in Measure"
summary: "Every sequence of measurable real-valued functions that is Cauchy in measure on an arbitrary measure space converges in measure to a measurable real-valued function."
tags: ["measure-theory", "convergence-in-measure", "completeness"]
aliases: ["Completeness-Convergence-In-Measure", "Friedman Corollary 2.4.4"]
lean: ["AnalysisBase.Lp.exists_tendstoInMeasure_of_cauchyInMeasure"]
challenge: "Challenges.AnalysisBase.Lp.MeasureComplements"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a measure space and let $(f_n)_{n \in \mathbb{N}}$ be a sequence of measurable functions $f_n : \alpha \to \mathbb{R}$. Suppose that $(f_n)$ is Cauchy in measure: for every real $\varepsilon > 0$,

$$\mu\bigl(\{x \in \alpha \mid \lvert f_n(x) - f_m(x) \rvert \ge \varepsilon\}\bigr) \to 0 \qquad \text{as } (n, m) \to \infty.$$

Then there exists a measurable function $g : \alpha \to \mathbb{R}$ such that $f_n \to g$ in measure with respect to $\mu$.

## Why it matters

Completeness of convergence in measure (the Riesz–Weyl theorem) is the foundation for showing equivalence of simple-function definitions of integrability and for extracting almost everywhere convergent subsequences from $L^p$-Cauchy sequences.

## Proof idea

Extract a strictly increasing subsequence $(n_k)$ such that the sets $E_k = \{x \mid \lvert f_{n_k}(x) - f_{n_{k+1}}(x) \rvert \ge 2^{-(k+1)}\}$ satisfy $\mu(E_k) \le 2^{-k}$. Outside the measurable null set $S = \limsup_k E_k$, the subsequence $(f_{n_k}(x))$ is Cauchy in $\mathbb{R}$ by geometric comparison and hence converges pointwise to a limit $g(x)$; setting $g = 0$ on $S$ makes $g$ measurable. The tail sets $F_m = \bigcup_{k \ge m} E_k$ have $\mu(F_m) \le 2 \cdot 2^{-m}$ and control $\{x \mid \lvert f_{n_m}(x) - g(x) \rvert \ge \varepsilon / 2\}$, and the triangle inequality transfers convergence in measure from $(f_{n_m})$ to the full sequence $(f_n)$.

## Fidelity

- **Source:** Avner Friedman, *Foundations of Modern Analysis* (Dover, 1982), Chapter 2, Section 2.4, Corollary 2.4.4, printed p. 39.
- **Differences:** Friedman works with measurable extended real-valued functions that are finite $\mu$-almost everywhere; the Lean theorem works with genuine real-valued measurable functions `f : ℕ → α → ℝ` and produces an everywhere real-valued measurable limit `g : α → ℝ`. Modifying extended real-valued a.e. finite functions on a null set leaves all sets `{x | ε ≤ |f n x - f m x|}` unchanged up to a null set, so the mathematical content is equivalent. No finiteness or $\sigma$-finiteness assumption is imposed on $\mu$.
- **Vacuity check:** The Cauchy-in-measure hypothesis uses `Filter.atTop` on `ℕ × ℕ` (equivalent to `∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, ...`) and `TendstoInMeasure` is Mathlib's standard definition; no degenerate conventions occur.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.MeasureComplements`

**Lean:** `AnalysisBase.Lp.exists_tendstoInMeasure_of_cauchyInMeasure`, in `AnalysisBase.Lp.MeasureComplements`

```lean
AnalysisBase.Lp.exists_tendstoInMeasure_of_cauchyInMeasure.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {f : ℕ → α → ℝ} (hf : ∀ (n : ℕ), Measurable (f n))
  (hcauchy :
    ∀ (ε : ℝ),
      0 < ε → Filter.Tendsto (fun p => μ {x | ε ≤ |f p.1 x - f p.2 x|}) Filter.atTop (nhds 0)) :
  ∃ g, Measurable g ∧ MeasureTheory.TendstoInMeasure μ f Filter.atTop g
```

**Proof record:** [[Completeness-Convergence-In-Measure.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
