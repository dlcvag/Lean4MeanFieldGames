---
type: "theorem"
title: "Narrow lower semicontinuity of integrals of lower semicontinuous functions"
summary: "On a metric space, integrating a lower semicontinuous extended-real function bounded below by a real constant defines a narrowly lower semicontinuous functional on $\\mathcal{P}(X)$."
tags: ["analysis", "optimal-transport", "measure-theory", "semicontinuity", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Transport.lowerSemicontinuous_integral_narrow"]
challenge: "Challenges.AnalysisBase.Transport.NarrowConvergence"
sources: ["Bog07"]
authored_by: ["antigravity"]
---

## Statement

Let $(X, d)$ be a metric space equipped with its Borel $\sigma$-algebra, and let $f : X \to [-\infty, +\infty]$ be a lower semicontinuous function for which there exists $c \in \mathbb{R}$ such that $c \le f(x)$ for all $x \in X$. Then the functional $\mathcal{P}(X) \to [-\infty, +\infty]$ given by
$$
\mu \longmapsto \int_X f^+\,d\mu - \int_X f^-\,d\mu
$$
(where $f^+(x) = \max(f(x), 0)$ and $f^-(x) = \max(-f(x), 0)$ are integrated via the lower Lebesgue integral) is lower semicontinuous with respect to the topology of narrow convergence on $\mathcal{P}(X)$.

## Why it matters

Narrow lower semicontinuity of integral functionals with lower semicontinuous cost functions is the key step in proving existence of optimal transport plans (Kantorovich's theorem) and minimizers of variational mean-field game energies.

## Proof idea

Shift $f$ by $C = \max(-c, 0) \ge 0$ to obtain a nonnegative lower semicontinuous function $g : X \to [0, \infty]$ with $\int f^+ d\mu - \int f^- d\mu = \int g\,d\mu - C$. Approximate $g$ from below by an increasing sequence of dyadic step functions built from open strict superlevel sets, approximate each open-set indicator from below by bounded continuous functions on the metric space $X$, and apply monotone convergence together with the fact that a pointwise supremum of continuous functionals on $\mathcal{P}(X)$ is lower semicontinuous.

## Fidelity

No source prints this statement in this form; it is a project lemma, and its statement is checked on its own. The nearest local source is Bogachev (2007), Vol. II, Corollary 8.2.5, printed p. 185, which gives $\liminf_\alpha\int f\,d\mu_\alpha\ge\int f\,d\mu$ for a bounded lower semicontinuous $f$ and a net converging weakly to a $\tau$-additive (for example Radon) Borel probability measure, and Proposition 8.9.8, printed pp. 215–216, which gives lower semicontinuity of the integral functional of a nonnegative bounded lower semicontinuous Borel function (as $\mu\mapsto\int f\,d\mu^+$) on the space of $\tau$-additive measures with the weak topology. Both are for bounded $f$; the Lean statement allows extended-real, possibly unbounded above, $f$ bounded below, on all of $\mathcal P(X)$ for a metric space $X$. The bounded case is context, not a source for the statement. Differences from that context:
- The Lean theorem is stated on $\mathcal{P}(X)$ (`ProbabilityMeasure X`) with the narrow topology, and is a statement about the functional (lower semicontinuity of the map), not about nets of measures.
- The integral is formulated in `EReal` as the difference of two `lintegral`s (`∫⁻ x, (f x).toENNReal ∂μ - ∫⁻ x, (-f x).toENNReal ∂μ`) rather than as a real-valued Bochner integral, so that unbounded-above functions with value $+\infty$ are handled faithfully without Bochner's zero fallback for non-integrable functions.

Vacuity check: the lower bound `∃ c : ℝ, ∀ x : X, (c : EReal) ≤ f x` avoids the vacuous `BddBelow` on `OrderBot EReal` and guarantees `(-f x).toENNReal ≤ ENNReal.ofReal (-c)` everywhere, so the negative-part integral is always finite (`< ⊤`) and no `⊤ - ⊤` indeterminacy occurs.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Transport.NarrowConvergence`

**Lean:** `AnalysisBase.Transport.lowerSemicontinuous_integral_narrow`, in `AnalysisBase.Transport.NarrowConvergence`

```lean
AnalysisBase.Transport.lowerSemicontinuous_integral_narrow.{u_1} {X : Type u_1} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] {f : X → EReal} (hf : LowerSemicontinuous f)
  (hbdd : ∃ c, ∀ (x : X), ↑c ≤ f x) :
  LowerSemicontinuous fun μ =>
    ↑(∫⁻ (x : X), (f x).toENNReal ∂↑μ) - ↑(∫⁻ (x : X), (-f x).toENNReal ∂↑μ)
```

**Proof record:** [[Integral-Lsc-Narrow.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
