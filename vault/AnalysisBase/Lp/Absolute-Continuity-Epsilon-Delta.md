---
type: "theorem"
title: "Epsilon-Delta Characterization of Absolute Continuity"
summary: "If a measure (or finite signed measure) is absolutely continuous with respect to another and finite on sets of finite measure, then small μ-measure forces small ν-measure uniformly."
tags: ["measure-theory", "absolute-continuity", "signed-measure"]
aliases: ["Absolute-Continuity-Epsilon-Delta", "Friedman Theorem 2.12.2"]
lean: ["AnalysisBase.Lp.exists_delta_of_absolutelyContinuous", "AnalysisBase.Lp.exists_delta_totalVariation_of_absolutelyContinuous"]
challenge: "Challenges.AnalysisBase.Lp.MeasureComplements"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mathcal{M})$ be a measurable space.

1. Let $\mu$ and $\nu$ be measures on $\alpha$ such that $\nu(E) < \infty$ for every measurable set $E$ with $\mu(E) < \infty$, and suppose $\nu \ll \mu$. Then for every real $\varepsilon > 0$, there exists a real $\delta > 0$ such that $\nu(E) < \varepsilon$ for every measurable set $E$ with $\mu(E) < \delta$.
2. Let $\mu$ and $\nu$ be finite signed measures on $\alpha$ such that $\nu(E) = 0$ for every measurable set $E$ with $\lvert \mu \rvert(E) = 0$. Then for every real $\varepsilon > 0$, there exists a real $\delta > 0$ such that $\lvert \nu \rvert(E) < \varepsilon$ for every measurable set $E$ with $\lvert \mu \rvert(E) < \delta$.

## Why it matters

The $\varepsilon$-$\delta$ criterion turns null-set absolute continuity into a uniform quantitative estimate on sets of small measure, which is used repeatedly in equi-integrability, Radon–Nikodym arguments, and compactness of measures.

## Proof idea

For part (1), argue by contradiction: if no such $\delta > 0$ exists for some $\varepsilon > 0$, pick measurable sets $E_n$ with $\mu(E_n) < 2^{-n}$ and $\nu(E_n) \ge \varepsilon$. Since $\sum_n \mu(E_n) \le 2 < \infty$, the Borel–Cantelli lemma gives $\mu(\limsup_n E_n) = 0$, hence $\nu(\limsup_n E_n) = 0$ by absolute continuity. Moreover $\mu(\bigcup_n E_n) < \infty$ implies $\nu(\bigcup_n E_n) < \infty$, so reverse Fatou's lemma yields $\varepsilon \le \limsup_n \nu(E_n) \le \nu(\limsup_n E_n) = 0$, a contradiction. Part (2) reduces to part (1) applied to the finite total-variation measures $\lvert \mu \rvert$ and $\lvert \nu \rvert$.

## Fidelity

- **Source:** Avner Friedman, *Foundations of Modern Analysis* (Dover, 1982), Chapter 2, Section 2.12, Theorem 2.12.2, printed p. 68.
- **Differences:** Friedman defines signed measures as extended real-valued countably additive set functions taking at most one of $\pm\infty$, so their total variations can be infinite measures; by his Lemma 2.12.1 (p. 68), $\nu \ll \mu$ is equivalent to $\lvert \nu \rvert \ll \lvert \mu \rvert$. Lean captures the full possibly-infinite strength in `exists_delta_of_absolutelyContinuous` for general `Measure α` (retaining `∀ E, MeasurableSet E → μ E < ∞ → ν E < ∞`), and also provides the specialization `exists_delta_totalVariation_of_absolutelyContinuous` for Mathlib's finite `SignedMeasure α` using Friedman's Definition 2.12.1 (`μ.totalVariation E = 0 → ν E = 0`) rather than Mathlib's strictly stronger `ν ≪ᵥ μ`.
- **Vacuity check:** The finiteness hypothesis `∀ E, MeasurableSet E → μ E < ∞ → ν E < ∞` is non-vacuous and necessary (without it, `dν = x⁻¹ dx` on `(0, 1)` is a counterexample); inequalities in `ℝ≥0∞` use `ENNReal.ofReal δ` and `ENNReal.ofReal ε` with `0 < ε` and `0 < δ`, avoiding truncation at zero.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.MeasureComplements`

**Lean:** `AnalysisBase.Lp.exists_delta_of_absolutelyContinuous`, in `AnalysisBase.Lp.MeasureComplements`

```lean
AnalysisBase.Lp.exists_delta_of_absolutelyContinuous.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ ν : MeasureTheory.Measure α} (hfin : ∀ (E : Set α), MeasurableSet E → μ E < ⊤ → ν E < ⊤)
  (hac : ν.AbsolutelyContinuous μ) {ε : ℝ} (hε : 0 < ε) :
  ∃ δ, 0 < δ ∧ ∀ (E : Set α), MeasurableSet E → μ E < ENNReal.ofReal δ → ν E < ENNReal.ofReal ε
```

**Proof record:** [[Absolute-Continuity-Epsilon-Delta.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
