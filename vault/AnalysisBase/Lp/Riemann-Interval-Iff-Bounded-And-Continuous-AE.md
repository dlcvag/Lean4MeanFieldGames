---
type: "theorem"
title: "Riemann integrability on an interval, unconditional form of Lebesgue's criterion"
summary: "A real function on [a, b] with a < b is Riemann-integrable if and only if it is bounded on [a, b] and continuous within [a, b] at almost every point of [a, b]."
tags: ["measure-theory", "integration", "riemann-integral", "lebesgue-criterion", "project-lemma"]
aliases: ["Unconditional Lebesgue criterion"]
lean: ["AnalysisBase.Lp.riemannIntegrable_iff_isBounded_and_continuousWithinAt_ae"]
challenge: "Challenges.AnalysisBase.Lp.RiemannLebesgue"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $a, b \in \mathbb{R}$ with $a < b$, and let $f : \mathbb{R} \to \mathbb{R}$. Then $f$ is Riemann-integrable on $[a, b]$ (in the sense of the one-dimensional box integral with Riemann integration parameters and the volume of boxes, on the box with endpoints $a$ and $b$) if and only if both of the following hold:
- $f$ is bounded on $[a, b]$;
- for Lebesgue-almost every $x \in [a, b]$, $f$ is continuous within $[a, b]$ at $x$.

## Why it matters

It is the form of Lebesgue's criterion without a standing boundedness hypothesis, and [[Lebesgue-Criterion-Riemann-Integrability]], which assumes boundedness, follows from it.

## Proof idea

Apply [[Box-Lebesgue-Criterion-Riemann-Integrability]] to the one-dimensional box on the index set with one element and transport the statement along the measure-preserving identification of $\mathbb{R}^{\{0\}}$ with $\mathbb{R}$, under which the closed box becomes $[a, b]$.

## Fidelity

This is the version of Lebesgue's criterion, Friedman, *Foundations of Modern Analysis*, Theorem 2.11.1, without the standing hypothesis that $f$ is bounded; it has no separate statement in that source, so no source is listed. Merging this note with [[Lebesgue-Criterion-Riemann-Integrability]] would be the better long-term shape. The Lean statement transports $f$ to the function $x \mapsto f(x_0)$ on $\mathbb{R}^{\mathrm{Fin}\,1}$ and takes the box $[a, b]$, encoded as a box with $a < b$. Continuity is within $[a, b]$ and the measure is Lebesgue measure restricted to $[a, b]$, so that the statement depends only on the values of $f$ on $[a, b]$.

Vacuity check: both sides of the equivalence hold for $f = 0$ and fail for $f(x) = 1/x$ on $[0, 1]$ (or any unbounded function), so the equivalence is neither trivially true nor trivially false. The predicates are Propositions and the almost-everywhere statement refers to Lebesgue measure restricted to $[a, b]$, which has positive mass because $a < b$, so no junk value of an integral or of `fderiv` is involved. No project-specific definition enters the statement.

No source prints this result; it is a project lemma. The book cited above is background only.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.RiemannLebesgue`

**Lean:** `AnalysisBase.Lp.riemannIntegrable_iff_isBounded_and_continuousWithinAt_ae`, in `AnalysisBase.Lp.RiemannLebesgue`

```lean
AnalysisBase.Lp.riemannIntegrable_iff_isBounded_and_continuousWithinAt_ae {a b : ℝ} (hab : a < b)
  {f : ℝ → ℝ} :
  BoxIntegral.Integrable { lower := fun x => a, upper := fun x => b, lower_lt_upper := ⋯ }
      BoxIntegral.IntegrationParams.Riemann (fun x => f (x 0)) BoxIntegral.BoxAdditiveMap.volume ↔
    Bornology.IsBounded (f '' Set.Icc a b) ∧
      ∀ᵐ (x : ℝ) ∂MeasureTheory.volume.restrict (Set.Icc a b), ContinuousWithinAt f (Set.Icc a b) x
```

**Proof record:** [[Riemann-Interval-Iff-Bounded-And-Continuous-AE.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
