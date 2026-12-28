---
type: "theorem"
title: "The de la Vall\u00e9e-Poussin criterion"
summary: "A bound on a superlinear function of a family makes it uniformly integrable."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.uniformIntegrable_of_lintegral_superlinear_le"]
challenge: "Challenges.AnalysisBase.Lp.ValleePoussin"
task: "VALLEE-POUSSIN"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $\mu$ be a finite measure and $(f_i)$ a family in $L^1(\mu)$. If $G : [0, \infty) \to [0, \infty)$ is continuous with $G(t)/t \to \infty$ as $t \to \infty$, and $\int G(|f_i|)\, d\mu \le C$ for all $i$, then $(f_i)$ is uniformly integrable and bounded in $L^1$.

## Why it matters

MFG densities are only bounded in $L^1$, a non-reflexive space, so compactness must come from uniform integrability. The stationary and time-dependent papers get it from bounds on $\int m^\beta$ or $\int m \log m$, and these results turn such bounds into weakly convergent subsequences, and weak plus pointwise convergence into strong convergence.

## Fidelity

Brezis (2011), Problem 23, question D1, printed p. 468, on a finite measure space, as here. $G$ is a function on $\mathbb{R}$, but only its values on $[0, \infty)$ enter. The bound uses the lower integral of $G(|f_i|)$ in $[0, \infty]$, so it can't hold vacuously when $G(|f_i|)$ isn't integrable, unlike a Bochner integral. The conclusion is Mathlib's `UniformIntegrable f 1 μ`, uniform integrability plus a uniform $L^1$ bound, which is Brezis's equi-integrability, conditions (a) and (b) of p. 466; his condition (c) is automatic for a finite measure.

## References

- [@brezisFunctionalAnalysisSobolev2010, Problem 23, part D, question 1, p. 468] exact: Brezis asks to show that $F$ is equi-integrable when $\int G(|f|) \le C$ for all $f \in F$ with $G$ continuous on $[0, \infty)$ and $G(t)/t \to \infty$, on a space of finite measure. The conclusion is stated here as Mathlib's `UniformIntegrable` for $p = 1$, which is his equi-integrability (a) and (b) of p. 466, with (c) automatic for a finite measure. Anchor: "Prove that F is equi-integrable".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.ValleePoussin`

**Lean:** `AnalysisBase.Lp.uniformIntegrable_of_lintegral_superlinear_le`, in `AnalysisBase.Lp.ValleePoussin`

```lean
AnalysisBase.Lp.uniformIntegrable_of_lintegral_superlinear_le.{u_1, u_2} {α : Type u_1}
  {x✝ : MeasurableSpace α} {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ]
  {ι : Type u_2} {f : ι → α → ℝ} (hf : ∀ (i : ι), MeasureTheory.Integrable (f i) μ) {G : ℝ → ℝ}
  (_hG0 : ∀ (t : ℝ), 0 ≤ t → 0 ≤ G t) (_hGc : ContinuousOn G (Set.Ici 0))
  (hG : Filter.Tendsto (fun t => G t / t) Filter.atTop Filter.atTop) {C : ℝ}
  (hC : ∀ (i : ι), ∫⁻ (x : α), ENNReal.ofReal (G |f i x|) ∂μ ≤ ENNReal.ofReal C) :
  MeasureTheory.UniformIntegrable f 1 μ
```

**Proof record:** [[Vallee-Poussin.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
