---
type: "theorem"
title: "Weak lower semicontinuity of convex integrals"
summary: "A weighted integral of a nonnegative convex integrand is lower semicontinuous under weak convergence in Lp."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.lintegral_le_liminf_of_weakly_tendsto"]
challenge: "Challenges.AnalysisBase.Convex.WeakLowerSemicontinuity"
task: "WEAK-LSC"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega, \mu)$ be a measure space, let $E$ be a finite-dimensional real normed space, let $1 \le p \le \infty$, let $f : E \to [0, \infty)$ be convex, and let $\theta \ge 0$ be almost everywhere measurable. If $u_n \to u$ weakly in $L^p(\mu; E)$, then
$$
\int_\Omega \theta \, f(u) \, d\mu \le \liminf_{n \to \infty} \int_\Omega \theta \, f(u_n) \, d\mu,
$$
where the integrals are in $[0, \infty]$.

## Why it matters

Limit passages in both the stationary and the time-dependent papers use it, with the density as the weight.

## Proof idea

The functional is convex, and lower semicontinuous for norm convergence by Fatou's lemma applied along an almost everywhere convergent subsequence. A convex, norm lower semicontinuous functional is weakly lower semicontinuous, by Mazur's lemma.

## Fidelity

Brezis (2011), Corollary 3.9, printed p. 61, gives the abstract principle: a convex function that is lower semicontinuous for the norm is weakly lower semicontinuous. The integral functional here is an instance. Weak convergence is written out against every continuous functional on $L^p$, so no weak topology appears in the statement. Integrals are in $[0, \infty]$, so no junk value from a non-integrable integrand can arise. A convex function on a finite-dimensional space is continuous, so no continuity hypothesis is needed. The weight need not be bounded.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.WeakLowerSemicontinuity`

**Lean:** `AnalysisBase.Convex.lintegral_le_liminf_of_weakly_tendsto`, in `AnalysisBase.Convex.WeakLowerSemicontinuity`

```lean
AnalysisBase.Convex.lintegral_le_liminf_of_weakly_tendsto.{u_1, u_2} {α : Type u_1}
  {x✝ : MeasurableSpace α} {μ : MeasureTheory.Measure α} {E : Type u_2} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
  (hf0 : ∀ (v : E), 0 ≤ f v) {θ : α → ℝ} (hθ : MeasureTheory.AEStronglyMeasurable θ μ)
  (hθ0 : ∀ᵐ (x : α) ∂μ, 0 ≤ θ x) {p : ENNReal} [Fact (1 ≤ p)] {u : ℕ → ↥(MeasureTheory.Lp E p μ)}
  {u₀ : ↥(MeasureTheory.Lp E p μ)}
  (hweak :
    ∀ (g : StrongDual ℝ ↥(MeasureTheory.Lp E p μ)),
      Filter.Tendsto (fun n => g (u n)) Filter.atTop (nhds (g u₀))) :
  ∫⁻ (x : α), ENNReal.ofReal (θ x * f (↑↑u₀ x)) ∂μ ≤
    Filter.liminf (fun n => ∫⁻ (x : α), ENNReal.ofReal (θ x * f (↑↑(u n) x)) ∂μ) Filter.atTop
```

**Proof record:** [[Weak-LSC-Convex-Integral.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
