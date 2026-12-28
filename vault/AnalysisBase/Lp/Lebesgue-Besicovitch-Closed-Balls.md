---
type: "theorem"
title: "Lebesgue--Besicovitch differentiation theorem on closed balls"
summary: "For a locally finite Borel measure mu on R^n and a locally integrable real-valued function f, closed-ball averages of f converge to f(x) as r -> 0+ for mu-almost every x."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.ae_tendsto_average_closedBall"]
challenge: "Challenges.AnalysisBase.Lp.LebesgueBesicovitch"
sources: ["evansgariepy2015"]
restates_mathlib: "VitaliFamily.ae_tendsto_average"
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$, let $\mathbb{R}^n$ be equipped with the Euclidean norm and its Borel $\sigma$-algebra, let $\mu$ be a locally finite Borel measure on $\mathbb{R}^n$, and let $f : \mathbb{R}^n \to \mathbb{R}$ be locally integrable with respect to $\mu$. For $x \in \mathbb{R}^n$ and $r \in \mathbb{R}$, let $\overline{B}(x, r) = \{y \in \mathbb{R}^n : \|y - x\| \le r\}$ denote the closed ball. Then for $\mu$-almost every $x \in \mathbb{R}^n$,
$$\lim_{r \to 0^+} \frac{1}{\mu(\overline{B}(x, r))} \int_{\overline{B}(x, r)} f(y) \, d\mu(y) = f(x),$$
where the ratio is interpreted as $0$ whenever $\mu(\overline{B}(x, r))$ is $0$ or $\infty$.

## Why it matters

Differentiating integrals with respect to general Radon measures—not only Lebesgue measure—recovers densities of singular and boundary measures, Polar decompositions of BV derivative measures, and Lebesgue-point properties of $L^p_{\mathrm{loc}}(\mu)$ functions.

## Proof idea

By Besicovitch's covering theorem on Euclidean space, closed balls form a Vitali family `(Besicovitch.vitaliFamily μ)` for any locally finite Borel measure $\mu$. Mathlib's Vitali differentiation theorem yields $\mu$-almost-everywhere convergence along the Vitali filter, which pulls back to $r \to 0^+$ via `Besicovitch.tendsto_filterAt`.

## Fidelity

Evans and Gariepy (2015), Section 1.7.1, Theorem 1.32, printed p. 53. Several conventions differ between the book and Lean: (1) the book's Radon measures are Borel-regular outer measures defined on all subsets of $\mathbb{R}^n$ and finite on compact sets, whereas Lean uses a `MeasureTheory.Measure` on the Borel $\sigma$-algebra of `EuclideanSpace ℝ (Fin n)` with `[IsLocallyFiniteMeasure μ]` (on $\mathbb{R}^n$, every locally finite Borel measure is automatically regular); (2) $f$ is real-valued (`f : EuclideanSpace ℝ (Fin n) → ℝ`), whereas the book defines $L^1_{\mathrm{loc}}$ for $[-\infty, \infty]$-valued functions (finite $\mu$-a.e.); and (3) the average `⨍ y in closedBall x r, f y ∂μ` is `(μ.real (closedBall x r))⁻¹ • ∫ y in closedBall x r, f y ∂μ`, which takes the value $0$ if $\mu(\overline{B}(x, r)) = 0$, though $\mu$-almost every point $x$ has $\mu(\overline{B}(x, r)) > 0$ for all $r > 0$.

## References

- [@evansgariepy2015, Theorem 1.32, p. 53] restricted: ours takes a locally finite Borel measure on `EuclideanSpace ℝ (Fin n)` instead of a Radon outer measure on all subsets, and a real-valued $f$ locally integrable for it, where the book allows $[-\infty, \infty]$-valued $f$ in $L^1_{\mathrm{loc}}$; the average over a closed ball is $0$ when its measure is $0$ or $\infty$ (the book assumes $0 < \mu(E) < \infty$ in its notation), which does not affect the almost-everywhere statement; the limit is along $r \to 0^+$. Anchor: "Differentiation Theorem".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.LebesgueBesicovitch`

**Lean:** `AnalysisBase.Lp.ae_tendsto_average_closedBall`, in `AnalysisBase.Lp.LebesgueBesicovitch`

```lean
AnalysisBase.Lp.ae_tendsto_average_closedBall {n : ℕ}
  (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) [MeasureTheory.IsLocallyFiniteMeasure μ]
  {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MeasureTheory.LocallyIntegrable f μ) :
  ∀ᵐ (x : EuclideanSpace ℝ (Fin n)) ∂μ,
    Filter.Tendsto (fun r => ⨍ (y : EuclideanSpace ℝ (Fin n)) in Metric.closedBall x r, f y ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f x))
```

**Proof record:** [[Lebesgue-Besicovitch-Closed-Balls.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
