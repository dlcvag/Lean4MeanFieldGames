---
type: "theorem"
title: "Interval integrability for the half-line wave formula"
summary: "If h is continuous on [0, ∞), then h is interval-integrable on [x - t, x + t] when 0 ≤ t ≤ x and on [t - x, x + t] when 0 ≤ x < t."
tags: ["pde", "hyperbolic", "wave-equation", "project-lemma"]
aliases: []
lean: ["PDEBase.Hyperbolic.waveHalfLine_intervalIntegrable"]
challenge: "Challenges.PDEBase.Hyperbolic.WaveHalfLine"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $h : \mathbb{R} \to \mathbb{R}$ be continuous on $[0, \infty)$, and let $x, t \in \mathbb{R}$ satisfy $x \ge 0$ and $t \ge 0$. Then:
1. if $t \le x$, then $h$ is interval-integrable with respect to Lebesgue measure on $[x - t, x + t]$;
2. if $x < t$, then $h$ is interval-integrable with respect to Lebesgue measure on $[t - x, x + t]$.

## Why it matters

This certifies that both interval integrals appearing in [[Wave-Half-Line-Formula]] are genuinely integrable on $[0, \infty) \times [0, \infty)$ and cannot evaluate to Mathlib's default zero value for non-integrable functions.

## Proof idea

In both cases ($0 \le t \le x$ and $0 \le x < t$), the closed interval between the integration endpoints is contained in $[0, \infty)$, so restricting the continuity of $h$ on $[0, \infty)$ to that compact interval yields interval integrability.

## Fidelity

This is an explicit formalization certificate accompanying Evans (2010), §2.4.1, formula (10), printed p. 69, where integrability of continuous $h$ on compact subintervals of $[0, \infty)$ is used implicitly. No source prints this statement: it is a project lemma, approved on the auditors' proof sketches.

Vacuity check: the hypotheses are satisfiable (e.g., $h \equiv 0$, $x = 1$, $t = 0$). No derivatives, integrals, or divisions appear in the hypotheses or conclusions, and there are no project-defined terms in the signature requiring definition-note links.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Hyperbolic.WaveHalfLine`

**Lean:** `PDEBase.Hyperbolic.waveHalfLine_intervalIntegrable`, in `PDEBase.Hyperbolic.WaveHalfLine`

```lean
PDEBase.Hyperbolic.waveHalfLine_intervalIntegrable {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Ici 0))
  {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
  (t ≤ x → IntervalIntegrable h MeasureTheory.volume (x - t) (x + t)) ∧
    (x < t → IntervalIntegrable h MeasureTheory.volume (t - x) (x + t))
```

**Proof record:** [[Wave-Half-Line-Integrable.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
