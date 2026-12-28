---
type: "theorem"
title: "Lusin's Theorem"
summary: "Every measurable map f : ℝⁿ → ℝᵐ restricted to a finite-measure measurable set A is continuous on a compact subset K ⊆ A whose complement in A has arbitrarily small measure."
tags: ["measure-theory", "lusin-theorem", "regularity"]
aliases: ["Lusin-Theorem", "Evans-Gariepy Theorem 1.14"]
lean: ["AnalysisBase.Lp.lusin_theorem"]
challenge: "Challenges.AnalysisBase.Lp.Lusin"
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $n, m \in \mathbb{N}$, let $\mu$ be a locally finite Borel measure on $\mathbb{R}^n$, let $f : \mathbb{R}^n \to \mathbb{R}^m$ be measurable, and let $A \subseteq \mathbb{R}^n$ be a measurable set with $\mu(A) < \infty$. Then for every $\varepsilon \in (0, \infty]$, there exists a compact subset $K \subseteq A$ such that $\mu(A \setminus K) < \varepsilon$ and $f$ is continuous on $K$.

## Why it matters

Lusin's theorem shows that measurable functions on Euclidean spaces are nearly continuous on finite-measure sets, underpinning continuous approximation, Radon measure duality, and fine properties of functions.

## Proof idea

Fix a countable topological basis $(b_k)_{k \in \mathbb{N}}$ of $\mathbb{R}^m$. For each $k$, use inner compactness regularity of the locally finite Borel measure $\mu$ on $\mathbb{R}^n$ to choose compact subsets $K_{1,k} \subseteq A \cap f^{-1}(b_k)$ and $K_{2,k} \subseteq A \setminus f^{-1}(b_k)$ whose complements in those sets have measure $< \delta_k / 2$ with $\sum_k \delta_k < \varepsilon$. Setting $K = \bigcap_k (K_{1,k} \cup K_{2,k})$ gives a compact subset of $A$ with $\mu(A \setminus K) < \varepsilon$, and on $K$ each preimage $f^{-1}(b_k) \cap K = K_{2,k}^c \cap K$ is relatively open, so $f$ is continuous on $K$.

## Fidelity

- **Source:** L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (CRC Press, 2015), Chapter 1, Section 1.2, Theorem 1.14, printed p. 21.
- **Differences:** Not an exact match: a restricted case of Theorem 1.14. The book has a Borel regular measure $\mu$ on $\mathbb{R}^n$ and a $\mu$-measurable function $f$ and set $A$, with $\mu(A)<\infty$ and $\varepsilon>0$; the Lean statement, on `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`, assumes `[IsLocallyFiniteMeasure μ]` (a hypothesis the book does not make) and Borel measurability of `f` and of `A` (`Measurable f`, `MeasurableSet A`), which is stronger than $\mu$-measurability. The tolerance is `ε : ℝ≥0∞` with `0 < ε`, which also allows `ε = ∞`.
- **Vacuity check:** All hypotheses (`IsLocallyFiniteMeasure μ`, `Measurable f`, `MeasurableSet A`, `μ A ≠ ∞`, `0 < ε`) are standard and non-vacuous.

## References

- [@evansgariepy2015, Theorem 1.14, p. 21] restricted: the book takes a Borel regular measure $\mu$ on $\mathbb{R}^n$ and $\mu$-measurable $f$ and $A$; ours assumes $\mu$ locally finite Borel and $f$, $A$ Borel measurable, and allows the tolerance $\varepsilon \in (0, \infty]$. Anchor: "Lusin’s Theorem".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Lusin`

**Lean:** `AnalysisBase.Lp.lusin_theorem`, in `AnalysisBase.Lp.Lusin`

```lean
AnalysisBase.Lp.lusin_theorem {n m : ℕ} {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))}
  [MeasureTheory.IsLocallyFiniteMeasure μ] {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  (hf : Measurable f) {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hμA : μ A ≠ ⊤)
  {ε : ENNReal} (hε : 0 < ε) : ∃ K ⊆ A, IsCompact K ∧ μ (A \ K) < ε ∧ ContinuousOn f K
```

**Proof record:** [[Lusin-Theorem.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
