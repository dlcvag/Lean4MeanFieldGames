---
type: "theorem"
title: "Interval integrability for the 1D wave Duhamel formula"
summary: "If f is continuous on ℝ × [0, ∞), then for all x ∈ ℝ and t ≥ 0 both the inner spatial integral and outer time integral in the 1D wave Duhamel formula are interval-integrable."
tags: ["pde", "hyperbolic", "wave-equation", "duhamel", "project-lemma"]
aliases: []
lean: ["PDEBase.Hyperbolic.waveDuhamel_intervalIntegrable"]
challenge: "Challenges.PDEBase.Hyperbolic.WaveDuhamel"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ be such that $(y, s) \mapsto f(y, s)$ is continuous on $\mathbb{R} \times [0, \infty)$, let $x \in \mathbb{R}$, and let $t \ge 0$. Then:
1. for every $s \in [0, t]$, the function $y \mapsto f(y, s)$ is interval-integrable with respect to Lebesgue measure on $[x - (t - s), x + (t - s)]$; and
2. the function $s \mapsto \int_{x - (t - s)}^{x + (t - s)} f(y, s)\,dy$ is interval-integrable with respect to Lebesgue measure on $[0, t]$.

## Why it matters

This certifies that both iterated interval integrals in [[Wave-Duhamel-Formula-1D]] are genuinely integrable for all $x \in \mathbb{R}$ and $t \ge 0$, ensuring that the formula never evaluates to Mathlib's default zero value.

## Proof idea

For each fixed $s \in [0, t]$, $y \mapsto f(y, s)$ is continuous on $\mathbb{R}$ and hence interval-integrable on every compact interval. Introducing the spatial primitive $P(a, s) = \int_0^a f(y, s)\,dy$, joint continuity of $f$ implies joint continuity of $P$ on $\mathbb{R} \times [0, \infty)$, so $s \mapsto P(x + (t - s), s) - P(x - (t - s), s)$ is continuous on $[0, t]$ and therefore interval-integrable on $[0, t]$.

## Fidelity

No printed source states this; it is a project lemma. It accompanies Evans (2010), §2.4.2, formula (41) and Example (i), printed p. 81, which write the iterated integral of [[Wave-Duhamel-Formula-1D]] as an ordinary integral. Evans uses this integral for classically regular forcing (Theorem 4 there, stated for $n \ge 2$, assumes $f \in C^{\lfloor n/2 \rfloor + 1}$) and never states its integrability as a result, let alone for merely continuous $f$. The lemma assumes only continuity of $f$ on $\mathbb{R} \times [0, \infty)$, which is all that integrability needs, so that the formula's integrals are ordinary ones and do not take Lean's default value $0$.

Vacuity check: the hypotheses are satisfiable (e.g., $f \equiv 0$, $x = 0$, $t = 1$). No derivatives or divisions appear in the signature, and there are no project-defined terms in the signature requiring definition-note links.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Hyperbolic.WaveDuhamel`

**Lean:** `PDEBase.Hyperbolic.waveDuhamel_intervalIntegrable`, in `PDEBase.Hyperbolic.WaveDuhamel`

```lean
PDEBase.Hyperbolic.waveDuhamel_intervalIntegrable {f : ℝ → ℝ → ℝ}
  (hf : ContinuousOn (fun p => f p.1 p.2) (Set.univ ×ˢ Set.Ici 0)) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
  (∀ s ∈ Set.Icc 0 t,
      IntervalIntegrable (fun y => f y s) MeasureTheory.volume (x - (t - s)) (x + (t - s))) ∧
    IntervalIntegrable (fun s => ∫ (y : ℝ) in x - (t - s)..x + (t - s), f y s) MeasureTheory.volume
      0 t
```

**Proof record:** [[Wave-Duhamel-Integrable-1D.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
