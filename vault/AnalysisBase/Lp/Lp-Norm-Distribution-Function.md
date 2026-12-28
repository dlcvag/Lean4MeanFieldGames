---
type: "theorem"
title: "Layer-Cake Representation of the $L^p$ Norm"
summary: "For 0 < p < ∞ and any a.e. strongly measurable function f, ‖f‖_{Lᵖ(μ)}^p = p ∫₀^∞ μ{x | t < ‖f(x)‖} t^{p-1} dt."
tags: ["lp-spaces", "layer-cake", "distribution-function"]
aliases: ["Lp-Norm-Distribution-Function", "Folland Proposition 6.24"]
lean: ["AnalysisBase.Lp.lp_norm_distribution_function"]
challenge: "Challenges.AnalysisBase.Lp.Marcinkiewicz"
sources: ["FollandRealAnalysis"]
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a measure space, let $F$ be a normed additive commutative group, let $p \in \mathbb{R}$ with $0 < p$, and let $f : \alpha \to F$ be almost everywhere strongly measurable with respect to $\mu$. Then

$$\|f\|_{L^p(\mu)}^p = p \int_{(0, \infty)} \mu\bigl(\{x \in \alpha \mid t < \|f(x)\|\}\bigr) \, t^{p - 1} \, dt$$

as an equality in $[0, \infty]$.

## Why it matters

The layer-cake formula expresses the $L^p$ norm purely in terms of the distribution function $t \mapsto \mu(\{t < \|f\|\})$, which is the key identity turning weak-type estimates into strong $L^p$ bounds in Marcinkiewicz interpolation and Sobolev embedding proofs.

## Proof idea

By definition of `eLpNorm`, $\|f\|_{L^p(\mu)}^p = \int_\alpha \|f(x)\|_e^p \, d\mu(x) = \int_\alpha \|f(x)\|^p \, d\mu(x)$. Applying Mathlib's layer-cake formula `MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul` to the nonnegative almost everywhere measurable function $x \mapsto \|f(x)\|$ yields the right-hand side.

## Fidelity

- **Source:** G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed. (Wiley, 1999), Chapter 6, Section 6.4, Proposition 6.24 (which has no parts), printed p. 198.
- **Differences:** Exact match on any measure space $(\alpha, \mu)$ for any normed group `F`, stated as an identity in `ℝ≥0∞` using the lower Lebesgue integral `∫⁻` (so it holds without assuming $f \in L^p(\mu)$).
- **Vacuity check:** Uses `∫⁻` in `ℝ≥0∞` so both sides are well-defined (possibly $\infty$) for every `AEStronglyMeasurable f μ` and `0 < p`.

## References

- [@FollandRealAnalysis, Proposition 6.24, p. 198] generalized: Folland states it for a measurable function $f$ on a measure space, with the distribution function $\lambda_f(\alpha) = \mu(\{|f| > \alpha\})$ and $\int |f|^p\,d\mu = p \int_0^\infty \alpha^{p-1} \lambda_f(\alpha)\,d\alpha$ for $0 < p < \infty$, and ours is for $f$ almost everywhere strongly measurable with values in any normed group, and in the form $\Vert f \Vert_{L^p}^p$ with $\lambda_f$ taken as the measure of $\{t < \Vert f \Vert\}$. Both sides are in $[0,\infty]$. Anchor: "6.24 Proposition".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Marcinkiewicz`

**Lean:** `AnalysisBase.Lp.lp_norm_distribution_function`, in `AnalysisBase.Lp.Marcinkiewicz`

```lean
AnalysisBase.Lp.lp_norm_distribution_function.{u_1, u_2} {α : Type u_1} {F : Type u_2}
  [MeasurableSpace α] {μ : MeasureTheory.Measure α} [NormedAddCommGroup F] {p : ℝ} (hp : 0 < p)
  {f : α → F} (hf : MeasureTheory.AEStronglyMeasurable f μ) :
  MeasureTheory.eLpNorm f (ENNReal.ofReal p) μ ^ p =
    ENNReal.ofReal p * ∫⁻ (t : ℝ) in Set.Ioi 0, μ {x | t < ‖f x‖} * ENNReal.ofReal (t ^ (p - 1))
```

**Proof record:** [[Lp-Norm-Distribution-Function.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
