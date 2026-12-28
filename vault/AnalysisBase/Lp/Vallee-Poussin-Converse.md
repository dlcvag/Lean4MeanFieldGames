---
type: "theorem"
title: "The converse of the de la Vall\u00e9e-Poussin criterion"
summary: "Every uniformly integrable family bounded in L1 has a bounded superlinear convex functional."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.exists_superlinear_of_uniformIntegrable"]
challenge: "Challenges.AnalysisBase.Lp.ValleePoussin"
task: "VALLEE-POUSSIN-CONVERSE"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $\mu$ be a finite measure and $(f_i)$ a family in $L^1(\mu)$ that is uniformly integrable and bounded in $L^1$. Then there is a convex, strictly increasing $G : [0, \infty) \to [0, \infty)$ with $G(t)/t \to \infty$ and a constant $C$ with $\int G(|f_i|)\, d\mu \le C$ for all $i$.

## Why it matters

MFG densities are only bounded in $L^1$, a non-reflexive space, so compactness must come from uniform integrability. The stationary and time-dependent papers get it from bounds on $\int m^\beta$ or $\int m \log m$, and these results turn such bounds into weakly convergent subsequences, and weak plus pointwise convergence into strong convergence.

## Fidelity

Brezis (2011), Problem 23, question D2, printed p. 469, on a finite measure space, as here. Brezis asks for $G$ convex and increasing; this statement asks for strictly increasing, which is stronger and follows by adding $t$ to $G$, since the family is bounded in $L^1$. The hypothesis is Mathlib's `UniformIntegrable f 1 μ`, Brezis's equi-integrability as in [[Vallee-Poussin]], and the bound uses the lower integral, so it isn't vacuous.

## References

- [@brezisFunctionalAnalysisSobolev2010, Problem 23, part D, question 2, p. 469] generalized: Brezis assumes $\Omega$ of finite measure, $F \subset L^1$ equi-integrable, and asks for a convex increasing $G$ with $G(t)/t \to \infty$ and $\int G(|f|) \le C$; here $G$ is strictly increasing, the hypothesis is Mathlib's uniform integrability together with a bound in $L^1$ (his conditions (a), (b), (c) of p. 466), and the measure is any finite measure. Anchor: "Conversely, assume that F is equi-integrable".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.ValleePoussin`

**Lean:** `AnalysisBase.Lp.exists_superlinear_of_uniformIntegrable`, in `AnalysisBase.Lp.ValleePoussin`

```lean
AnalysisBase.Lp.exists_superlinear_of_uniformIntegrable.{u_1, u_2} {α : Type u_1}
  {x✝ : MeasurableSpace α} {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ]
  {ι : Type u_2} {f : ι → α → ℝ} (hf : ∀ (i : ι), MeasureTheory.Integrable (f i) μ)
  (hui : MeasureTheory.UniformIntegrable f 1 μ) :
  ∃ G,
    (∀ (t : ℝ), 0 ≤ t → 0 ≤ G t) ∧
      ConvexOn ℝ (Set.Ici 0) G ∧
        StrictMonoOn G (Set.Ici 0) ∧
          Filter.Tendsto (fun t => G t / t) Filter.atTop Filter.atTop ∧
            ∃ C, ∀ (i : ι), ∫⁻ (x : α), ENNReal.ofReal (G |f i x|) ∂μ ≤ ENNReal.ofReal C
```

**Proof record:** [[Vallee-Poussin-Converse.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
