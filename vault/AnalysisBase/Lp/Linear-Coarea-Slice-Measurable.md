---
type: "theorem"
title: "Measurability of linear coarea slices"
summary: "For a linear map between finite-dimensional inner product spaces with domain dimension at least codomain dimension, the Hausdorff measure of slices of a Lebesgue-measurable set is almost-everywhere measurable."
tags: ["analysis", "lp-spaces", "measure-theory", "coarea"]
aliases: []
lean: ["AnalysisBase.Lp.aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton"]
challenge: "Challenges.AnalysisBase.Lp.LinearCoarea"
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ and $F$ be finite-dimensional real inner product spaces equipped with their Borel $\sigma$-algebras and canonical Lebesgue (volume) measures, with $\dim F \le \dim E$.
Let $L : E \to F$ be a linear map and let $A \subseteq E$ be Lebesgue-measurable (null-measurable with respect to volume on $E$).
Then the slice-measure function
$$
y \longmapsto \mathcal{H}_{\mathrm{E}}^{\dim E - \dim F}(A \cap L^{-1}\{y\})
$$
from $F$ to $[0, \infty]$, where $\mathcal{H}_{\mathrm{E}}^{d}$ denotes $d$-dimensional Euclidean Hausdorff measure, is almost-everywhere measurable with respect to volume on $F$.

## Why it matters

Measurability of the fiber-measure function $y \mapsto \mathcal{H}^{n-m}(A \cap L^{-1}\{y\})$ is the prerequisite for integrating it in [[Linear-Coarea-Formula]] and, via local linear approximation of Lipschitz maps, for the general coarea formula.

## Proof idea

Factor $L = S \circ O^*$ via polar decomposition with $O : F \to E$ satisfying $O^* \circ O = \operatorname{id}_F$ and $S : F \to F$ symmetric. If $\det S = 0$, then the slice measure vanishes outside $\operatorname{range} S$, which has volume zero, so the function is almost-everywhere zero and hence almost-everywhere measurable. If $\det S \ne 0$, reduce to $O^*$ by the invertible linear change of variables $S^{-1}$; orthogonal splitting $E \cong F \times \ker(O^*)$ turns the slice measure into a product-measure fiber, whose almost-everywhere measurability follows from Tonelli's theorem on a Borel representative of $A$.

## Fidelity

Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §3.4.1, Lemma 3.4(i), printed p. 126.

Lemma 3.4(i) is stated for $L : \mathbb{R}^n \to \mathbb{R}^m$ with $m \le n$; Lean states the theorem for arbitrary finite-dimensional real inner product spaces $E, F$ with $\dim F \le \dim E$ (and provides the Euclidean specialization in the same module). Lean uses Mathlib's Euclidean Hausdorff measure `μHE[d]` (`MeasureTheory.Measure.euclideanHausdorffMeasure d`), which normalizes Hausdorff measure to agree with Lebesgue measure on $\mathbb{R}^d$, matching Evans–Gariepy's $\mathcal{H}^d$. Lebesgue measurability of sets and $[0, \infty]$-valued functions on Borel spaces is expressed by `NullMeasurableSet A volume` and `AEMeasurable … volume`; as noted in the module docstring, strict Borel measurability fails when $0 < \operatorname{rank} L < \dim F$.

Vacuity check: all dimensions $0 \le \dim F \le \dim E$ are valid, `volume` is canonical non-degenerate Haar/Lebesgue measure on finite-dimensional real inner product spaces, `NullMeasurableSet` and `AEMeasurable` are the genuine completed-Lebesgue measurability predicates, and no partial functions or default values occur. No project-specific definition enters the statement.

## References

- [@evansgariepy2015, Lemma 3.4(i), p. 126] generalized: the book states it for $L : \mathbb{R}^n \to \mathbb{R}^m$ with $m \le n$; ours is for arbitrary finite-dimensional real inner product spaces $E, F$ with $\dim F \le \dim E$, with Mathlib's Euclidean Hausdorff measure, null-measurable $A$ for volume, and Lebesgue measurability of the slice function expressed as `AEMeasurable`. Anchor: "The coarea formula".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.LinearCoarea`

**Lean:** `AnalysisBase.Lp.aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton`, in `AnalysisBase.Lp.LinearCoarea`

```lean
AnalysisBase.Lp.aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton.{u_1, u_2}
  {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (L : E →ₗ[ℝ] F)
  (hmn : Module.finrank ℝ F ≤ Module.finrank ℝ E) {A : Set E}
  (hA : MeasureTheory.NullMeasurableSet A MeasureTheory.volume) :
  AEMeasurable
    (fun y =>
      (MeasureTheory.Measure.euclideanHausdorffMeasure (Module.finrank ℝ E - Module.finrank ℝ F))
        (A ∩ ⇑L ⁻¹' {y}))
    MeasureTheory.volume
```

**Proof record:** [[Linear-Coarea-Slice-Measurable.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
