---
type: "theorem"
title: "Coarea formula for linear maps"
summary: "Integrating the Euclidean Hausdorff measure of fibers of a linear map over the codomain equals the coarea Jacobian times the volume of the set."
tags: ["analysis", "lp-spaces", "measure-theory", "coarea"]
aliases: []
lean: ["AnalysisBase.Lp.lintegral_euclideanHausdorffMeasure_inter_preimage_singleton"]
challenge: "Challenges.AnalysisBase.Lp.LinearCoarea"
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ and $F$ be finite-dimensional real inner product spaces equipped with their Borel $\sigma$-algebras and canonical Lebesgue (volume) measures, with $\dim F \le \dim E$.
Let $L : E \to F$ be a linear map and let $A \subseteq E$ be Lebesgue-measurable (null-measurable with respect to volume on $E$).
Then, in $[0, \infty]$,
$$
\int_F \mathcal{H}_{\mathrm{E}}^{\dim E - \dim F}(A \cap L^{-1}\{y\}) \, dy
= \sqrt{\det(L \circ L^*)} \, \operatorname{vol}(A),
$$
where $\mathcal{H}_{\mathrm{E}}^{d}$ denotes $d$-dimensional Euclidean Hausdorff measure, $L^*$ is the Hilbert-space adjoint of $L$, and the integral is the lower Lebesgue integral with respect to volume on $F$.

## Why it matters

The linear coarea formula is the core linear-algebraic identity behind the general coarea formula for Lipschitz maps $f : \mathbb{R}^n \to \mathbb{R}^m$ ($m \le n$) and the slicing of sets of finite perimeter.

## Proof idea

Apply polar decomposition $L = S \circ O^*$ with $O^* \circ O = \operatorname{id}_F$ and $S$ symmetric. By [[Linear-Coarea-Formula-Polar]], the integral equals $\lvert \det S \rvert \operatorname{vol}(A)$. Since $L \circ L^* = S^2$, we have $\det(L \circ L^*) = (\det S)^2 = \lvert \det S \rvert^2 \ge 0$, so $\sqrt{\det(L \circ L^*)} = \lvert \det S \rvert$.

## Fidelity

Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §3.4.1, Lemma 3.4(ii), printed p. 126.

Lemma 3.4(ii) is stated for $L : \mathbb{R}^n \to \mathbb{R}^m$ ($m \le n$) with coarea Jacobian $\llbracket L \rrbracket = \lvert \det S \rvert$ (Definition 3.4(ii), p. 111) and $\mathcal{H}^{n-m}$. Lean states the formula for arbitrary finite-dimensional real inner product spaces $E, F$ with $\dim F \le \dim E$, writes $\llbracket L \rrbracket$ directly as `Real.sqrt (LinearMap.det (L ∘ₗ adjoint L))` (which agrees with $\lvert \det S \rvert$ by Theorem 3.6(ii), p. 111), and uses Mathlib's normalized Euclidean Hausdorff measure `μHE[d]` and `[0, ∞]`-valued `∫⁻` integral.

Vacuity check: `L ∘ₗ adjoint L` is positive semidefinite so `LinearMap.det (L ∘ₗ adjoint L) ≥ 0` and `Real.sqrt` is never evaluated on a negative number; `∫⁻` is the genuine Lebesgue integral in `ℝ≥0∞` (never defaulting to $0$ on non-integrable functions) and handles both finite and infinite `volume A`, including the convention $0 \cdot \infty = 0$ when $\operatorname{rank} L < \dim F$. All dimensions $0 \le \dim F \le \dim E$ are valid. No project-specific definition enters the statement.

## References

- [@evansgariepy2015, Lemma 3.4(ii), p. 126] generalized: the book works on $\mathbb{R}^n \to \mathbb{R}^m$ with $n \ge m$ and the Jacobian $\llbracket L \rrbracket = |\det S|$ of Definition 3.4(ii); ours is for arbitrary finite-dimensional real inner product spaces with $\dim F \le \dim E$ and writes the Jacobian as $\sqrt{\det(L \circ L^*)}$ (equal by Theorem 3.6(ii), p. 111), uses Mathlib's Euclidean Hausdorff measure with the lower integral in $[0, \infty]$ and null-measurable $A$. Anchor: "The coarea formula".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.LinearCoarea`

**Lean:** `AnalysisBase.Lp.lintegral_euclideanHausdorffMeasure_inter_preimage_singleton`, in `AnalysisBase.Lp.LinearCoarea`

```lean
AnalysisBase.Lp.lintegral_euclideanHausdorffMeasure_inter_preimage_singleton.{u_1, u_2}
  {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (L : E →ₗ[ℝ] F)
  (hmn : Module.finrank ℝ F ≤ Module.finrank ℝ E) {A : Set E}
  (hA : MeasureTheory.NullMeasurableSet A MeasureTheory.volume) :
  ∫⁻ (y : F),
      (MeasureTheory.Measure.euclideanHausdorffMeasure (Module.finrank ℝ E - Module.finrank ℝ F))
        (A ∩ ⇑L ⁻¹' {y}) =
    ENNReal.ofReal √(LinearMap.det (L ∘ₗ LinearMap.adjoint L)) * MeasureTheory.volume A
```

**Proof record:** [[Linear-Coarea-Formula.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
