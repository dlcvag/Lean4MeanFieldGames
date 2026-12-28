---
type: "theorem"
title: "Coarea formula for linear maps on $\\mathbb{R}^n \\to \\mathbb{R}^m$"
summary: "Integrating the Hausdorff measure of fibers of a linear map from n-dimensional to m-dimensional Euclidean space over the codomain equals the coarea Jacobian times the volume of the set."
tags: ["analysis", "lp-spaces", "measure-theory", "coarea"]
aliases: []
lean: ["AnalysisBase.Lp.lintegral_euclideanHausdorffMeasure_inter_preimage_singleton_euclideanSpace"]
challenge: "Challenges.AnalysisBase.Lp.LinearCoarea"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $m \le n$ be natural numbers, let $L : \mathbb{R}^n \to \mathbb{R}^m$ be a linear map, and let $A \subseteq \mathbb{R}^n$ be Lebesgue-measurable (null-measurable with respect to Lebesgue measure on $\mathbb{R}^n$). Then, in $[0, \infty]$,
$$
\int_{\mathbb{R}^m} \mathcal{H}_{\mathrm{E}}^{n-m}(A \cap L^{-1}\{y\}) \, dy
= \sqrt{\det(L \circ L^*)} \, \mathcal{L}^n(A),
$$
where $\mathcal{H}_{\mathrm{E}}^{d}$ denotes $d$-dimensional Euclidean Hausdorff measure, $L^*$ is the adjoint of $L$ with respect to the Euclidean inner products, $\det(L \circ L^*)$ is the determinant of the linear map $L \circ L^* : \mathbb{R}^m \to \mathbb{R}^m$, and the integral is the Lebesgue integral of a $[0,\infty]$-valued function with respect to Lebesgue measure on $\mathbb{R}^m$.

## Why it matters

This is the case of [[Linear-Coarea-Formula]] in the coordinates $\mathbb{R}^n \to \mathbb{R}^m$ in which the coarea formula for Lipschitz maps is stated and applied.

## Proof idea

Apply [[Linear-Coarea-Formula]] with $E = \mathbb{R}^n$ and $F = \mathbb{R}^m$, whose dimensions are $n$ and $m$.

## Fidelity

This is the specialization of [[Linear-Coarea-Formula]] to $E = \mathbb{R}^n$ and $F = \mathbb{R}^m$, and it matches the form of Evans–Gariepy, Lemma 3.4(ii), which is stated for $\mathbb{R}^n \to \mathbb{R}^m$ with $m \le n$. The source's statement is already covered by the general note, so merging the two into one note would be the better long-term shape. As there, the coarea Jacobian is written as $\sqrt{\det(L \circ L^*)}$. The spaces are `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)` with their standard volume, and the Hausdorff dimension $n - m$ is a natural-number subtraction, which is the true difference because $m \le n$ is a hypothesis.

Vacuity check: the hypothesis $m \le n$ holds for all $m \le n$, including $m = 0$ and $m = n$. The map $L \circ L^*$ is positive semidefinite, so its determinant is nonnegative and the square root is never taken of a negative number. The integral is the lower Lebesgue integral in $[0,\infty]$, so no non-integrable function is silently given the value $0$, and when $\operatorname{rank} L < m$ the right-hand side is $0 \cdot \mathcal{L}^n(A) = 0$ even if $\mathcal{L}^n(A) = \infty$, which is the correct value of the left-hand side. No project-specific definition enters the statement.

## References

- [@evansgariepy2015, Lemma 3.4(ii), p. 126] variant: the book states it for $L : \mathbb{R}^n \to \mathbb{R}^m$ with $n \ge m$ and $\llbracket L \rrbracket = |\det S|$ from the polar factorization; ours writes the Jacobian as $\sqrt{\det(L \circ L^*)}$, equal by Theorem 3.6(ii) (p. 111), uses Mathlib's normalized Euclidean Hausdorff measure, and takes $A$ null-measurable for Lebesgue measure on `EuclideanSpace ℝ (Fin n)` with the lower integral in $[0, \infty]$. Anchor: "The coarea formula".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.LinearCoarea`

**Lean:** `AnalysisBase.Lp.lintegral_euclideanHausdorffMeasure_inter_preimage_singleton_euclideanSpace`, in `AnalysisBase.Lp.LinearCoarea`

```lean
AnalysisBase.Lp.lintegral_euclideanHausdorffMeasure_inter_preimage_singleton_euclideanSpace
  {n m : ℕ} (hmn : m ≤ n) (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
  {A : Set (EuclideanSpace ℝ (Fin n))}
  (hA : MeasureTheory.NullMeasurableSet A MeasureTheory.volume) :
  ∫⁻ (y : EuclideanSpace ℝ (Fin m)),
      (MeasureTheory.Measure.euclideanHausdorffMeasure (n - m)) (A ∩ ⇑L ⁻¹' {y}) =
    ENNReal.ofReal √(LinearMap.det (L ∘ₗ LinearMap.adjoint L)) * MeasureTheory.volume A
```

**Proof record:** [[Linear-Coarea-Formula-Euclidean.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
