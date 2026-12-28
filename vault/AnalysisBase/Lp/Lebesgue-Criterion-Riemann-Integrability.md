---
type: "theorem"
title: "Lebesgue's Criterion for Riemann Integrability"
summary: "A bounded real-valued function on [a, b] (a < b) is Riemann-integrable if and only if it is continuous within [a, b] at Lebesgue-almost every point of [a, b]."
tags: ["measure-theory", "integration", "riemann-integral", "lebesgue-criterion"]
aliases: ["Lebesgue-Criterion-Riemann-Integrability", "Friedman Theorem 2.11.1"]
lean: ["AnalysisBase.Lp.riemannIntegrable_iff_continuousWithinAt_ae"]
challenge: "Challenges.AnalysisBase.Lp.RiemannLebesgue"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $a, b \in \mathbb{R}$ with $a < b$, and let $f : \mathbb{R} \to \mathbb{R}$ be bounded on the compact interval $[a, b]$. Then $f$ is Riemann-integrable on $[a, b]$ (with respect to the one-dimensional box integral with Riemann parameters and volume additive map) if and only if $f$ is continuous within $[a, b]$ at Lebesgue-almost every point of $[a, b]$.

## Why it matters

Lebesgue's criterion characterizes Riemann integrability completely in measure-theoretic terms, explaining both why piecewise-continuous functions are Riemann-integrable and where the Riemann integral falls short compared to the Lebesgue integral.

## Proof idea

At the box level, if $f$ is Riemann-integrable on $I$, then for each $n \in \mathbb{N}$ the set of points in $\overline{I}$ where the oscillation of $f$ within $\overline{I}$ exceeds $1/(n+1)$ can be covered (up to boundary faces of measure zero) by subboxes of a fine partition whose total volume is arbitrarily small; hence the set of discontinuity points has Lebesgue measure zero. Conversely, boundedness and almost-everywhere continuity within $\overline{I}$ imply Riemann integrability via Mathlib's `BoxIntegral.integrable_of_bounded_and_ae_continuousWithinAt`. Transporting along the measure-preserving homeomorphism $(\mathrm{Fin}\,1 \to \mathbb{R}) \simeq \mathbb{R}$ gives the one-dimensional equivalence.

## Fidelity

- **Source:** Avner Friedman, *Foundations of Modern Analysis* (Dover, 1982), Chapter 2, Section 2.11, Theorem 2.11.1, printed p. 62.
- **Differences:** Continuity is stated as `ContinuousWithinAt f (Icc a b) x` under `volume.restrict (Icc a b)` so that the statement depends only on the values of `f` on `[a, b]`, matching Friedman's domain `[a, b]`. Since `(a, b)` is open and `{a, b}` is null, this is equivalent to a.e. `ContinuousAt f x` on `[a, b]` for total functions `f : ℝ → ℝ`. The module also proves the unconditional version `riemannIntegrable_iff_isBounded_and_continuousWithinAt_ae` and the $d$-dimensional box version.
- **Vacuity check:** The hypotheses `a < b` and `Bornology.IsBounded (f '' Icc a b)` are non-vacuous and necessary (without boundedness, an unbounded function discontinuous only at a countable set is not Riemann-integrable).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.RiemannLebesgue`

**Lean:** `AnalysisBase.Lp.riemannIntegrable_iff_continuousWithinAt_ae`, in `AnalysisBase.Lp.RiemannLebesgue`

```lean
AnalysisBase.Lp.riemannIntegrable_iff_continuousWithinAt_ae {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
  (hb : Bornology.IsBounded (f '' Set.Icc a b)) :
  BoxIntegral.Integrable { lower := fun x => a, upper := fun x => b, lower_lt_upper := ⋯ }
      BoxIntegral.IntegrationParams.Riemann (fun x => f (x 0)) BoxIntegral.BoxAdditiveMap.volume ↔
    ∀ᵐ (x : ℝ) ∂MeasureTheory.volume.restrict (Set.Icc a b), ContinuousWithinAt f (Set.Icc a b) x
```

**Proof record:** [[Lebesgue-Criterion-Riemann-Integrability.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
