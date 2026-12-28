---
type: "theorem"
title: "Fundamental lemma of the calculus of variations on an interval"
summary: "A function continuous on (0,T) that integrates to zero against every smooth test function with compact support in (0,T) vanishes on (0,T)."
tags: ["analysis", "calculus-of-variations", "project-lemma"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.eqOn_zero_of_integral_mul_eq_zero", "AnalysisBase.FunctionalAnalysis.eqOn_zero_of_integral_smul_eq_zero", "AnalysisBase.FunctionalAnalysis.eqOn_zero_of_ae_eq_zero_Ioo"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.FundamentalLemmaInterval"
task: "FUNDAMENTAL-LEMMA-INTERVAL-CONTINUOUS"
sources: []
authored_by: ["claude"]
---

## Statement

Let $T > 0$ (the Lean statements do not need it) and let $h : \mathbb{R} \to \mathbb{R}$ be continuous. If $\int_0^T \eta(t)\,h(t)\,dt = 0$ for every $C^\infty$ function $\eta$ with $\eta(0) = \eta(T) = 0$, then $h(t) = 0$ for every $t \in (0,T)$.

The library states the stronger form: for $\Phi : \mathbb{R} \to F$, with $F$ a real Banach space and $\Phi$ only continuous on $(0,T)$, it suffices that $\int_0^T \eta\,\Phi\,dt = 0$ for every smooth $\eta$ with compact support contained in $(0,T)$. The real form above follows, since such an $\eta$ vanishes at $0$ and $T$.

## Why it matters

This is the step that turns the weak Euler–Lagrange equation (stationarity of an action against all variations with fixed endpoints) into a pointwise equation. `PDEBase.Control.EulerLagrange` uses the auxiliary lemma `eqOn_zero_of_ae_eq_zero_Ioo` for this purpose.

## Proof idea

Mathlib's `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` shows that a locally integrable function with zero integral against all smooth functions compactly supported in an open set $U$ vanishes a.e. in $U$. Apply it with $U = (0,T)$; the integral over $\mathbb{R}$ equals the interval integral because the test function vanishes off $(0,T)$. A function continuous on $(0,T)$ that vanishes a.e. there vanishes at every point: otherwise it is nonzero on a small interval, which has positive measure.

## Fidelity

Hypotheses are on test functions only, and quantify over all smooth $\eta$ with compact support in $(0,T)$ (a class containing the bump functions). The integrals are interval integrals of continuous functions on a compact support inside $(0,T)$, hence integrable, so the hypothesis is not vacuous. If $T \le 0$ the interval $(0,T)$ is empty and the conclusion is trivial. Mathlib supplies the a.e. statement but not the continuous pointwise form or the interval-integral formulation; the note wraps `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`. The proof of the pointwise step was adapted from a paper package (a private formalization); no printed source is cited, since this is a standard fact.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.FundamentalLemmaInterval`

**Lean:** `AnalysisBase.FunctionalAnalysis.eqOn_zero_of_integral_mul_eq_zero`, in `AnalysisBase.FunctionalAnalysis.FundamentalLemmaInterval`

```lean
AnalysisBase.FunctionalAnalysis.eqOn_zero_of_integral_mul_eq_zero {T : ℝ} {h : ℝ → ℝ}
  (hh : Continuous h)
  (H : ∀ (η : ℝ → ℝ), ContDiff ℝ (↑⊤) η → η 0 = 0 → η T = 0 → ∫ (t : ℝ) in 0..T, η t * h t = 0)
  (t : ℝ) : t ∈ Set.Ioo 0 T → h t = 0
```

**Proof record:** [[Fundamental-Lemma-Interval.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
