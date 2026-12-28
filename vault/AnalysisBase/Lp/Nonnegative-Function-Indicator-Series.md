---
type: "theorem"
title: "Harmonic indicator-series representation of nonnegative measurable functions"
summary: "Every measurable function f : X -> [0, infinity] can be written pointwise as sum_{k >= 0} (k + 1)^{-1} 1_{A_k} for measurable sets A_k."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.exists_measurableSet_eq_tsum_indicator"]
challenge: "Challenges.AnalysisBase.Lp.DecompositionNonnegative"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $(X, \Sigma)$ be a measurable space and let $f : X \to [0, \infty]$ be a measurable function. There exists a sequence $(A_k)_{k \in \mathbb{N}}$ of measurable subsets of $X$ such that for every $x \in X$,
$$f(x) = \sum_{k = 0}^{\infty} \frac{1}{k + 1} \mathbf{1}_{A_k}(x)$$
in $[0, \infty]$.

## Why it matters

Representing an arbitrary nonnegative measurable function as a single fixed-weight series of characteristic functions reduces monotone-convergence and coarea identities for general measurable functions directly to measurable sets.

## Proof idea

Define partial sums $s_k : X \to [0, \infty]$ greedily by $s_0 = 0$ and $s_{k+1}(x) = s_k(x) + (k + 1)^{-1} \mathbf{1}_{A_k}(x)$, where $A_k = \{x \in X : (k + 1)^{-1} + s_k(x) \le f(x)\}$. Induction shows each $A_k$ is measurable and $s_k \le f$; if $\sup_k s_k(x) < f(x)$ at some point $x$, then eventually $(k + 1)^{-1} \le f(x) - \sup_n s_n(x)$, so $x \in A_k$ for all large $k$ and the tail diverges with the harmonic series, contradicting finiteness of $\sup_k s_k(x)$.

## Fidelity

Evans and Gariepy (2015), Section 1.1.4, Theorem 1.12, printed p. 19. The book states Theorem 1.12 for a $\mu$-measurable function $f : X \to [0, \infty]$ with respect to an outer measure $\mu$, indexing the sets from $k = 1$ with weight $1/k$; the Lean declaration works on an abstract `[MeasurableSpace X]` (which recovers the book's statement by equipping $X$ with the $\sigma$-algebra of $\mu$-measurable sets: with that $\sigma$-algebra a $\mu$-measurable function is exactly a measurable one, so the Lean statement is the more general) and shifts the index to $k \in \mathbb{N}$ with weight `((k : ℝ≥0∞) + 1)⁻¹`.

## References

- [@evansgariepy2015, Theorem 1.12, p. 19] generalized: the book takes a $\mu$-measurable $f : X \to [0, \infty]$ for an outer measure $\mu$ and sets $A_k$, $k \ge 1$, with weights $1/k$; ours is for any measurable space and measurable $f$, with the index shifted to $k \ge 0$ and weights $1/(k+1)$. Anchor: "Decomposition of nonnegative measurable".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.DecompositionNonnegative`

**Lean:** `AnalysisBase.Lp.exists_measurableSet_eq_tsum_indicator`, in `AnalysisBase.Lp.DecompositionNonnegative`

```lean
AnalysisBase.Lp.exists_measurableSet_eq_tsum_indicator.{u_1} {X : Type u_1} [MeasurableSpace X]
  {f : X → ENNReal} (hf : Measurable f) :
  ∃ A,
    (∀ (k : ℕ), MeasurableSet (A k)) ∧
      ∀ (x : X), f x = ∑' (k : ℕ), (A k).indicator (fun x => (↑k + 1)⁻¹) x
```

**Proof record:** [[Nonnegative-Function-Indicator-Series.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
