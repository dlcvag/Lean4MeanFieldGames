---
type: "theorem"
title: "Null measurability of the region under the graph of a nonnegative measurable function"
summary: "If f : R^n -> [0, infinity] is Lebesgue almost-everywhere measurable, then {(x, y) in R^n x R : 0 <= y <= f(x)} is null-measurable for Lebesgue measure on R^n x R."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.nullMeasurableSet_regionUnderGraph"]
challenge: "Challenges.AnalysisBase.Lp.RegionUnderGraph"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$, equip $\mathbb{R}^n$ and $\mathbb{R}^n \times \mathbb{R}$ with their Euclidean Borel $\sigma$-algebras and Lebesgue measures $\mathcal{L}^n$ and $\mathcal{L}^n \otimes \mathcal{L}^1$, and let $f : \mathbb{R}^n \to [0, \infty]$ be almost-everywhere measurable with respect to $\mathcal{L}^n$. Then the region under the graph of $f$,
$$\{(x, y) \in \mathbb{R}^n \times \mathbb{R} : 0 \le y \text{ and } y \le f(x)\}$$
(where $y \in \mathbb{R}$ with $0 \le y$ is embedded into $[0, \infty]$ for comparison with $f(x)$), is null-measurable with respect to $\mathcal{L}^n \otimes \mathcal{L}^1$, meaning it differs from a Borel set of $\mathbb{R}^n \times \mathbb{R}$ by a subset of an $(\mathcal{L}^n \otimes \mathcal{L}^1)$-null Borel set.

## Why it matters

Hypograph measurability connects integrals on $\mathbb{R}^n$ to product Lebesgue measure on $\mathbb{R}^{n+1}$ (layer-cake and Cavalieri formulas) and is used by Evans and Gariepy in Steiner symmetrization and the proof of the isodiametric inequality ($\mathcal{H}^n = \mathcal{L}^n$).

## Proof idea

Choose a Borel measurable representative $g : \mathbb{R}^n \to [0, \infty]$ equal to $f$ $\mathcal{L}^n$-almost everywhere. The set $\{(x, y) : 0 \le y \text{ and } y \le g(x)\}$ is Borel measurable in $\mathbb{R}^n \times \mathbb{R}$, and since projection onto $\mathbb{R}^n$ is quasi-measure-preserving for $\mathcal{L}^n \otimes \mathcal{L}^1$, $f(x) = g(x)$ holds for $(\mathcal{L}^n \otimes \mathcal{L}^1)$-almost every $(x, y)$, so the two hypographs agree up to a null set.

## Fidelity

Evans and Gariepy (2015), Section 2.2, Lemma 2.3, printed p. 87. The book defines $\mathcal{L}^n$ and $\mathcal{L}^{n+1}$ as outer measures on all subsets, so "$\mathcal{L}^n$-measurable" means measurable for the completed Lebesgue $\sigma$-algebra; in Mathlib, where `volume` on `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin n) × ℝ` is the Borel Lebesgue measure, Lebesgue measurability of $f$ and of the hypograph are faithfully represented by `AEMeasurable f volume` and `NullMeasurableSet ... volume`. For $0 \le y$, the comparison `ENNReal.ofReal y ≤ f x` matches $y \le f(x)$ in $[0, \infty]$, allowing $f(x) = \infty$.

## References

- [@evansgariepy2015, Lemma 2.3, p. 87] exact: stated there as here, where $\mathcal{L}^n$-measurability of $f$ and $\mathcal{L}^{n+1}$-measurability of the region are expressed as `AEMeasurable` and `NullMeasurableSet` for volume. Anchor: "under the graph of".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.RegionUnderGraph`

**Lean:** `AnalysisBase.Lp.nullMeasurableSet_regionUnderGraph`, in `AnalysisBase.Lp.RegionUnderGraph`

```lean
AnalysisBase.Lp.nullMeasurableSet_regionUnderGraph {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ENNReal}
  (hf : AEMeasurable f MeasureTheory.volume) :
  MeasureTheory.NullMeasurableSet {p | 0 ≤ p.2 ∧ ENNReal.ofReal p.2 ≤ f p.1} MeasureTheory.volume
```

**Proof record:** [[Region-Under-Graph-Null-Measurable.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
