---
type: "theorem"
title: "Approximate derivative vanishes almost everywhere on the zero set of a measurable function"
summary: "For any almost-everywhere measurable function $f : \\mathbb{R}^n \\to \\mathbb{R}^m$, $f$ has approximate Fréchet derivative $0$ at almost every point where $f(x) = 0$."
tags: ["analysis", "measure-theory", "differentiability", "fine-properties"]
aliases: []
lean: ["AnalysisBase.Lp.ae_hasApproxFDerivAt_zero", "AnalysisBase.Lp.ae_hasApproxFDerivAt_zero_of_eq_zero"]
challenge: "Challenges.AnalysisBase.Lp.ApproximateDifferentiability"
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $n, m \in \mathbb{N}$ and let $f : \mathbb{R}^n \to \mathbb{R}^m$ be almost-everywhere measurable with respect to Lebesgue measure $\mathcal{L}^n$. Then:

1. for $\mathcal{L}^n$-almost every $x$ in the zero set $\{x \in \mathbb{R}^n : f(x) = 0\}$, the zero linear map $0 : \mathbb{R}^n \to \mathbb{R}^m$ is an [[Has-Approx-FDeriv-At|approximate Fréchet derivative]] of $f$ at $x$;
2. equivalently, for $\mathcal{L}^n$-almost every $x \in \mathbb{R}^n$, if $f(x) = 0$ then $0$ is an approximate Fréchet derivative of $f$ at $x$.

## Why it matters

Provides the directly usable measurable-function form of the zero-set locality theorem for approximate derivatives, in both restricted-measure and implication-almost-everywhere forms.

## Proof idea

Since $f$ is `AEMeasurable` and $\{0\}$ is measurable in $\mathbb{R}^m$, the preimage $\{x : f(x) = 0\}$ is `NullMeasurableSet`, so `ae_hasApproxFDerivAt_zero_of_nullMeasurableSet` applies immediately.

## Fidelity

Evans and Gariepy Theorem 6.3 states this for every $f : \mathbb{R}^n \to \mathbb{R}^m$ with no hypothesis on $f$, and its printed proof shows only uniqueness. This note reads it as existence of the approximate derivative $0$ almost everywhere on $\{f = 0\}$, and adds the hypothesis that $f$ is almost-everywhere measurable, because some measurability is needed for the existence reading: for $f = 0$ on a Vitali set $V \subseteq [0, 1]$ and $1$ elsewhere, $0$ is an approximate derivative at no point of $V = \{f = 0\}$. Evans and Gariepy's Definition 6.1, Theorem 6.3 and Section 6.1.3 supply no measurability assumption, and Theorem 1.35, the density theorem, assumes measurability explicitly. The point is recorded in `paper_registry/misprints/EvansGariepy2015.md` (row 1) and as the finding `EG-6-3-MEASURABILITY`.

This is Evans and Gariepy (2015), Theorem 6.3 (second assertion), printed p. 262, for $\mathcal{L}^n$-measurable functions. The challenge `Challenges.AnalysisBase.Lp.ApproximateDifferentiability` states the target independently.

Vacuity check: satisfied by every measurable function $f : \mathbb{R}^n \to \mathbb{R}^m$.

## References

- [@evansgariepy2015, Theorem 6.3, p. 262] restricted: the book states the second assertion for every `f` with no hypothesis, read here as existence of the approximate derivative 0 a.e. on `{f = 0}`; ours adds the hypothesis that `f` is a.e. measurable, needed for that reading (Vitali counterexample). Anchor: "approximate derivative is unique".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.ApproximateDifferentiability`

**Lean:** `AnalysisBase.Lp.ae_hasApproxFDerivAt_zero`, in `AnalysisBase.Lp.ApproximateDifferentiability`

```lean
AnalysisBase.Lp.ae_hasApproxFDerivAt_zero {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  (hf : AEMeasurable f MeasureTheory.volume) :
  ∀ᵐ (x : EuclideanSpace ℝ (Fin n)) ∂MeasureTheory.volume.restrict {x | f x = 0},
    AnalysisBase.Lp.HasApproxFDerivAt f 0 x
```

**Proof record:** [[Approx-FDeriv-Zero-Set.proof]]

## Lean dependencies

- [[Has-Approx-FDeriv-At]]
<!-- generated:end -->
