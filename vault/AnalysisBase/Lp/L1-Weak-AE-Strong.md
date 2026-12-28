---
type: "theorem"
title: "Weak and pointwise convergence give strong convergence in L1"
summary: "A sequence converging weakly in L1 and almost everywhere converges in L1."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.tendsto_integral_abs_sub_of_weakL1_of_ae"]
challenge: "Challenges.AnalysisBase.Lp.DunfordPettis"
task: "L1-WEAK-AE-STRONG"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega, \mu)$ be a $\sigma$-finite measure space and $f_n, g \in L^1(\mu)$. If $\int f_n h \to \int g h$ for every $h \in L^\infty(\mu)$ and $f_n \to g$ almost everywhere, then $\int |f_n - g| \to 0$.

## Why it matters

MFG densities are only bounded in $L^1$, a non-reflexive space, so compactness must come from uniform integrability. The stationary and time-dependent papers get it from bounds on $\int m^\beta$ or $\int m \log m$, and these results turn such bounds into weakly convergent subsequences, and weak plus pointwise convergence into strong convergence.

## Fidelity

Brezis (2011), Problem 23, question C1, printed p. 468, on a $\sigma$-finite measure space, as here. Weak convergence is tested against representatives in $L^\infty$, as in [[Dunford-Pettis]], and every integral is of an integrable function, so none is a junk value.

## References

- [@brezisFunctionalAnalysisSobolev2010, Problem 23, part C, question 1, p. 468] exact: stated there for a sequence in L^1 on a σ-finite measure space, with weak convergence against L^∞ and a.e. convergence to f; ours names the limit g ∈ L^1 and tests against L^∞ representatives. Anchor: "Some applications".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.DunfordPettis`

**Lean:** `AnalysisBase.Lp.tendsto_integral_abs_sub_of_weakL1_of_ae`, in `AnalysisBase.Lp.DunfordPettis`

```lean
AnalysisBase.Lp.tendsto_integral_abs_sub_of_weakL1_of_ae.{u_1} {α : Type u_1}
  {x✝ : MeasurableSpace α} {μ : MeasureTheory.Measure α} [MeasureTheory.SigmaFinite μ]
  {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ (n : ℕ), MeasureTheory.Integrable (f n) μ)
  (hg : MeasureTheory.Integrable g μ)
  (hweak :
    ∀ (h : α → ℝ),
      MeasureTheory.MemLp h ⊤ μ →
        Filter.Tendsto (fun n => ∫ (x : α), f n x * h x ∂μ) Filter.atTop
          (nhds (∫ (x : α), g x * h x ∂μ)))
  (hae : ∀ᵐ (x : α) ∂μ, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (g x))) :
  Filter.Tendsto (fun n => ∫ (x : α), |f n x - g x| ∂μ) Filter.atTop (nhds 0)
```

**Proof record:** [[L1-Weak-AE-Strong.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
