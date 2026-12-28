---
type: "theorem"
title: "Approximate derivative vanishes almost everywhere on a measurable zero set"
summary: "If $\\{x : f(x) = 0\\}$ is Lebesgue measurable, then $f$ has approximate Fréchet derivative $0$ at almost every point of $\\{x : f(x) = 0\\}$."
tags: ["analysis", "measure-theory", "differentiability", "fine-properties"]
aliases: []
lean: ["AnalysisBase.Lp.ae_hasApproxFDerivAt_zero_of_nullMeasurableSet"]
challenge: "Challenges.AnalysisBase.Lp.ApproximateDifferentiability"
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $n, m \in \mathbb{N}$ and let $f : \mathbb{R}^n \to \mathbb{R}^m$ be such that the zero set $Z = \{x \in \mathbb{R}^n : f(x) = 0\}$ is null-measurable with respect to Lebesgue measure $\mathcal{L}^n$. Then for $\mathcal{L}^n$-almost every $x \in Z$, the zero linear map $0 : \mathbb{R}^n \to \mathbb{R}^m$ is an [[Has-Approx-FDeriv-At|approximate Fréchet derivative]] of $f$ at $x$.

## Why it matters

Establishes the locality property of approximate derivatives (two functions agreeing on a measurable set have the same approximate derivative almost everywhere on that set), a key tool for proving Rademacher-type and Sobolev/BV differentiability theorems.

## Proof idea

By the Lebesgue density theorem (`Besicovitch.ae_tendsto_measure_inter_div`) applied to the null-measurable set $Z$, $\mathcal{L}^n$-almost every $x \in Z$ is a density point of $Z$, meaning $\mathcal{L}^n(\overline{B}(x, r) \setminus Z) / \mathcal{L}^n(\overline{B}(x, r)) \to 0$ as $r \to 0^+$. At any such $x$, $\{y : \varepsilon \Vert y - x \Vert < \Vert f(y) \Vert\} \subseteq Z^c$, giving `HasApproxFDerivAt f 0 x`.

## Fidelity

Evans and Gariepy Theorem 6.3 states this for every $f : \mathbb{R}^n \to \mathbb{R}^m$ with no hypothesis on $f$, and its printed proof shows only uniqueness. This note reads it as existence of the approximate derivative $0$ almost everywhere on $\{f = 0\}$, and adds the hypothesis that $\{f = 0\}$ is null-measurable, because the existence reading is false without it (Vitali counterexample below). Evans and Gariepy's Definition 6.1, Theorem 6.3 and Section 6.1.3 supply no measurability assumption, and Theorem 1.35, the density theorem, assumes measurability explicitly. The point is recorded in `paper_registry/misprints/EvansGariepy2015.md` (row 1) and as the finding `EG-6-3-MEASURABILITY`.

This is Evans and Gariepy (2015), Theorem 6.3 (second assertion), printed p. 262, with the exact minimal measurability hypothesis `NullMeasurableSet {x | f x = 0} volume` (as documented in `docs/proposals/EG-APPROX-DIFFERENTIABILITY.md`, existence of `HasApproxFDerivAt f 0 x` a.e. on `{f = 0}` fails for the indicator of the complement of a Vitali set). The challenge `Challenges.AnalysisBase.Lp.ApproximateDifferentiability` states the target independently.

Vacuity check: satisfied by every measurable function $f$ (e.g. $f = 0$); `volume.restrict {x | f x = 0}` is genuine restricted Lebesgue measure.

## References

- [@evansgariepy2015, Theorem 6.3, p. 262] restricted: the book states the second assertion for every `f` with no hypothesis, read here as existence of the approximate derivative 0 a.e. on `{f = 0}`; ours adds the hypothesis that `{f = 0}` is null-measurable, needed for that reading (Vitali counterexample). Anchor: "approximate derivative is unique".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.ApproximateDifferentiability`

**Lean:** `AnalysisBase.Lp.ae_hasApproxFDerivAt_zero_of_nullMeasurableSet`, in `AnalysisBase.Lp.ApproximateDifferentiability`

```lean
AnalysisBase.Lp.ae_hasApproxFDerivAt_zero_of_nullMeasurableSet {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  (hZ : MeasureTheory.NullMeasurableSet {x | f x = 0} MeasureTheory.volume) :
  ∀ᵐ (x : EuclideanSpace ℝ (Fin n)) ∂MeasureTheory.volume.restrict {x | f x = 0},
    AnalysisBase.Lp.HasApproxFDerivAt f 0 x
```

**Proof record:** [[Approx-FDeriv-Zero-Set-NullMeasurable.proof]]

## Lean dependencies

- [[Has-Approx-FDeriv-At]]
<!-- generated:end -->
