---
type: "theorem"
title: "Lebesgue points of locally L^p functions for locally finite Borel measures"
summary: "For a locally finite Borel measure mu on R^n, 1 <= p < infinity, and f in L^p_loc(mu), closed-ball averages of |f(y) - f(x)|^p tend to 0 as r -> 0+ for mu-almost every x."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.ae_tendsto_average_norm_sub_rpow"]
challenge: "Challenges.AnalysisBase.Lp.LebesgueBesicovitch"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$, let $\mathbb{R}^n$ be equipped with the Euclidean norm and its Borel $\sigma$-algebra, let $\mu$ be a locally finite Borel measure on $\mathbb{R}^n$, let $p \in \mathbb{R}$ satisfy $1 \le p$, and let $f : \mathbb{R}^n \to \mathbb{R}$ belong to $L^p(\mu|_K)$ for every compact set $K \subseteq \mathbb{R}^n$. Write $\overline{B}(x, r) = \{y \in \mathbb{R}^n : \|y - x\| \le r\}$. Then for $\mu$-almost every $x \in \mathbb{R}^n$,
$$\lim_{r \to 0^+} \frac{1}{\mu(\overline{B}(x, r))} \int_{\overline{B}(x, r)} |f(y) - f(x)|^p \, d\mu(y) = 0,$$
where the ratio is interpreted as $0$ whenever $\mu(\overline{B}(x, r))$ is $0$ or $\infty$.

## Why it matters

Strong $L^p$ Lebesgue points strengthen scalar differentiation of integrals ([[Lebesgue-Besicovitch-Closed-Balls]]) by controlling $p$-th power oscillations on shrinking balls, yielding approximate continuity and pointwise representatives of Sobolev and BV functions.

## Proof idea

For each rational $q \in \mathbb{Q}$, the function $y \mapsto |f(y) - q|^p$ is locally $\mu$-integrable because compact sets have finite $\mu$-measure and $f \in L^p(\mu|_K)$. Applying [[Lebesgue-Besicovitch-Closed-Balls]] countably many times gives a single $\mu$-null set outside which closed-ball averages of $|f - q|^p$ converge to $|f(x) - q|^p$ for all $q \in \mathbb{Q}$; choosing $q$ close to $f(x)$ and applying $|f(y) - f(x)|^p \le 2^{p - 1}(|f(y) - q|^p + |q - f(x)|^p)$ sends the limsup below any $\varepsilon > 0$.

## Fidelity

Evans and Gariepy (2015), Section 1.7.1, Theorem 1.33, printed p. 54. As in [[Lebesgue-Besicovitch-Closed-Balls]], the book uses a Radon outer measure on all subsets of $\mathbb{R}^n$ and extended-real functions, whereas Lean uses a locally finite Borel measure `(μ : Measure (EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]` and real-valued functions `f : EuclideanSpace ℝ (Fin n) → ℝ`. Local $L^p$ membership ($1 \le p < \infty$, with $p : \mathbb{R}$ automatically finite) is expressed as `∀ K, IsCompact K → MemLp f (ENNReal.ofReal p) (μ.restrict K)`, which is equivalent to membership on bounded Borel sets because closed balls in $\mathbb{R}^n$ are compact. Definition 1.24 ("Lebesgue point") is not introduced as a separate predicate.

## References

- [@evansgariepy2015, Theorem 1.33, p. 54] restricted: ours takes a locally finite Borel measure on `EuclideanSpace ℝ (Fin n)` instead of a Radon outer measure, a real-valued $f$, and $p \in \mathbb{R}$ with $1 \le p$ (automatically finite), with local $L^p$ expressed as `MemLp` on the restriction to each compact set; the average over a closed ball is $0$ when its measure is $0$ or $\infty$, and Definition 1.24 of a Lebesgue point is not a separate predicate. Anchor: "Lebesgue points for Radon measures".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.LebesgueBesicovitch`

**Lean:** `AnalysisBase.Lp.ae_tendsto_average_norm_sub_rpow`, in `AnalysisBase.Lp.LebesgueBesicovitch`

```lean
AnalysisBase.Lp.ae_tendsto_average_norm_sub_rpow {n : ℕ}
  (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) [MeasureTheory.IsLocallyFiniteMeasure μ]
  {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ} (hp : 1 ≤ p)
  (hf :
    ∀ (K : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact K → MeasureTheory.MemLp f (ENNReal.ofReal p) (μ.restrict K)) :
  ∀ᵐ (x : EuclideanSpace ℝ (Fin n)) ∂μ,
    Filter.Tendsto
      (fun r => ⨍ (y : EuclideanSpace ℝ (Fin n)) in Metric.closedBall x r, ‖f y - f x‖ ^ p ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
```

**Proof record:** [[Lebesgue-Points-Lp.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
