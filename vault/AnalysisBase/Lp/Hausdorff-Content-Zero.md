---
type: "theorem"
title: "Vanishing Hausdorff measure from vanishing approximating content"
summary: "In an extended metric space with its Borel sigma-algebra, if the delta-approximating s-dimensional Hausdorff content of A vanishes for some delta in [0, infinity] and s >= 0, then the s-dimensional Hausdorff measure of A is zero."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.hausdorffMeasure_eq_zero_of_content_eq_zero"]
challenge: "Challenges.AnalysisBase.Lp.HausdorffBasics"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $X$ be an extended metric space equipped with its Borel $\sigma$-algebra, let $s \in \mathbb{R}$ satisfy $0 \le s$, let $A \subseteq X$, and let $\delta \in [0, \infty]$. Write $\operatorname{diam}(C) \in [0, \infty]$ for the extended metric diameter of $C \subseteq X$, and for each set $C \subseteq X$ set $g_s(C) = (\operatorname{diam} C)^s$ if $C$ is nonempty and $g_s(\emptyset) = 0$. Assume that
$$\inf \left\{ \sum_{n = 0}^{\infty} g_s(t_n) : (t_n)_{n \in \mathbb{N}} \text{ subsets of } X \text{ with } A \subseteq \bigcup_{n = 0}^{\infty} t_n \text{ and } \operatorname{diam}(t_n) \le \delta \text{ for all } n \right\} = 0.$$
Then $\mathcal{H}^s(A) = 0$, where $\mathcal{H}^s$ denotes the unnormalized $s$-dimensional Hausdorff Borel measure on $X$ evaluated as an outer measure on $A$.

## Why it matters

Showing $\mathcal{H}^s(A) = 0$ directly from the definition of Hausdorff measure appears to require coverings of arbitrarily small diameter $\delta \to 0^+$; this criterion shows it suffices to exhibit coverings with arbitrarily small $s$-dimensional sum at a single threshold $\delta$ (including $\delta = \infty$, i.e., no diameter restriction at all).

## Proof idea

For $s = 0$, if $A$ were nonempty then every cover would contain a nonempty set $t_n$ contributing $(\operatorname{diam} t_n)^0 = 1$, contradicting infimum $0$; for $s > 0$ (or uniformly via $\rho = \min(r, 1) > 0$ for any target diameter $r > 0$), choosing a cover $(t_n)$ with $\sum_n g_s(t_n) < \min(\varepsilon, \rho^s)$ forces every nonempty $t_n$ to satisfy $(\operatorname{diam} t_n)^s < \rho^s \le r^s$, hence $\operatorname{diam}(t_n) \le r$, bounding the $r$-approximating content below $\varepsilon$.

## Fidelity

Evans and Gariepy (2015), Section 2.1, Lemma 2.1, printed p. 85. Three differences from the source are worth noting: (1) the book works in $\mathbb{R}^n$ with $0 < \delta < \infty$, whereas the Lean declaration holds on any `[EMetricSpace X] [MeasurableSpace X] [BorelSpace X]` and any $\delta : \mathbb{R}_{\ge 0 \infty}$ (including $0$ and $\infty$); (2) the book's $\mathcal{H}^s$ is an outer measure normalized by $\alpha(s)/2^s$, whereas Mathlib's `μH[s]` (`MeasureTheory.Measure.hausdorffMeasure s`) is a Borel measure with no normalizing factor $\alpha(s)/2^s$ (evaluated on arbitrary $A \subseteq X$ via `toOuterMeasure`, and a positive constant factor does not affect vanishing when $s \ge 0$); and (3) the summand `⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s` assigns $0$ to empty cover elements even when $s = 0$ (where `0 ^ 0 = 1` in Lean).

## References

- [@evansgariepy2015, Lemma 2.1, p. 85] generalized: ours holds in any extended metric space with Borel sigma-algebra, for every `delta` in `[0, ∞]` (the book has `A` in `R^n` and `0 < delta < ∞`) and `s >= 0`; Mathlib's Hausdorff measure has no normalizing factor `alpha(s)/2^s`, and the content is an infimum over countable covers by sets of diameter at most `delta`. Anchor: "A convenient way to verify".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.HausdorffBasics`

**Lean:** `AnalysisBase.Lp.hausdorffMeasure_eq_zero_of_content_eq_zero`, in `AnalysisBase.Lp.HausdorffBasics`

```lean
AnalysisBase.Lp.hausdorffMeasure_eq_zero_of_content_eq_zero.{u_1} {X : Type u_1} [EMetricSpace X]
  [MeasurableSpace X] [BorelSpace X] {s : ℝ} (hs : 0 ≤ s) {A : Set X} {δ : ENNReal}
  (h :
    ⨅ t,
        ⨅ (_ : A ⊆ ⋃ n, t n),
          ⨅ (_ : ∀ (n : ℕ), Metric.ediam (t n) ≤ δ),
            ∑' (n : ℕ), ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s =
      0) :
  (MeasureTheory.Measure.hausdorffMeasure s) A = 0
```

**Proof record:** [[Hausdorff-Content-Zero.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
