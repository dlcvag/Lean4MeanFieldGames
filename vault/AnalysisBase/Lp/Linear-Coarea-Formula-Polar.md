---
type: "theorem"
title: "Coarea formula for linear maps (polar form)"
summary: "Given a polar factorization of a linear map, integrating the Euclidean Hausdorff measure of its fibers equals the absolute determinant of the symmetric factor times volume."
tags: ["analysis", "lp-spaces", "measure-theory", "coarea"]
aliases: []
lean: ["AnalysisBase.Lp.lintegral_euclideanHausdorffMeasure_inter_preimage_singleton_of_polar"]
challenge: "Challenges.AnalysisBase.Lp.LinearCoarea"
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ and $F$ be finite-dimensional real inner product spaces equipped with their Borel $\sigma$-algebras and canonical Lebesgue (volume) measures.
Let $L : E \to F$, $O : F \to E$, and $S : F \to F$ be linear maps such that $O^* \circ O = \operatorname{id}_F$, $S$ is symmetric, and $L = S \circ O^*$.
Then for every Lebesgue-measurable (volume null-measurable) subset $A \subseteq E$, in $[0, \infty]$,
$$
\int_F \mathcal{H}_{\mathrm{E}}^{\dim E - \dim F}(A \cap L^{-1}\{y\}) \, dy
= \lvert \det S \rvert \, \operatorname{vol}(A),
$$
where $\mathcal{H}_{\mathrm{E}}^{d}$ denotes $d$-dimensional Euclidean Hausdorff measure and the integral is the lower Lebesgue integral with respect to volume on $F$.

## Why it matters

This polar-factorization form matches Evans–Gariepy's Definition 3.4(ii) directly and decouples the geometric slicing argument from the existence of polar decompositions, serving as the main step in [[Linear-Coarea-Formula]].

## Proof idea

If $\det S = 0$, then $A \cap L^{-1}\{y\}$ is empty outside the proper subspace $\operatorname{range} S$ (which has volume zero), so both sides vanish. If $\det S \ne 0$, changing variables by $S^{-1}$ multiplies the integral by $\lvert \det S \rvert$ and reduces to $L = O^*$, where the linear isometry $F \times \ker(O^*) \cong E$ and Tonelli's theorem identify the fiber integral with $\operatorname{vol}(A)$.

## Fidelity

Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §3.4.1, Lemma 3.4(ii), printed p. 126, together with §3.2, Definition 3.4(ii), printed p. 111.

Note that the hypothesis `O* ∘ O = id_F` automatically forces $O$ to be injective and hence $\dim F \le \dim E$, so no separate dimension inequality is needed. The symmetry hypothesis `_hS : S.IsSymmetric` is accepted to match Definition 3.4(ii) (the proof itself does not even require symmetry of $S$). Both sides take values in `ℝ≥0∞` via `∫⁻` and `μHE[d]`, avoiding any integrability fallback.

Vacuity check: the polar-factorization hypotheses are satisfiable whenever $\dim F \le \dim E$ (by polar decomposition), `∫⁻` never defaults to $0$ on non-integrable functions, and the formula holds for finite and infinite `volume A` as well as all dimensions $0 \le \dim F \le \dim E$. No project-specific definition enters the statement.

## References

- [@evansgariepy2015, Lemma 3.4(ii), p. 126] generalized: the book takes $L : \mathbb{R}^n \to \mathbb{R}^m$ with $n \ge m$ and $L = S \circ O^*$ from the polar decomposition (Definition 3.4(ii), p. 111); ours is for arbitrary finite-dimensional real inner product spaces $E, F$ and any $O, S$ with $O^* \circ O = \mathrm{id}_F$, $S$ symmetric and $L = S \circ O^*$ (so $\dim F \le \dim E$ follows), with Mathlib's normalized Euclidean Hausdorff measure and null-measurable $A$ for volume. Anchor: "The coarea formula".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.LinearCoarea`

**Lean:** `AnalysisBase.Lp.lintegral_euclideanHausdorffMeasure_inter_preimage_singleton_of_polar`, in `AnalysisBase.Lp.LinearCoarea`

```lean
AnalysisBase.Lp.lintegral_euclideanHausdorffMeasure_inter_preimage_singleton_of_polar.{u_1, u_2}
  {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (L : E →ₗ[ℝ] F)
  {O : F →ₗ[ℝ] E} {S : F →ₗ[ℝ] F} (hO : LinearMap.adjoint O ∘ₗ O = LinearMap.id)
  (_hS : S.IsSymmetric) (hL : L = S ∘ₗ LinearMap.adjoint O) {A : Set E}
  (hA : MeasureTheory.NullMeasurableSet A MeasureTheory.volume) :
  ∫⁻ (y : F),
      (MeasureTheory.Measure.euclideanHausdorffMeasure (Module.finrank ℝ E - Module.finrank ℝ F))
        (A ∩ ⇑L ⁻¹' {y}) =
    ENNReal.ofReal |LinearMap.det S| * MeasureTheory.volume A
```

**Proof record:** [[Linear-Coarea-Formula-Polar.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
