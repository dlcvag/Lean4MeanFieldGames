---
type: "theorem"
title: "Bounded Invertibility of an Operator and Its Banach Adjoint"
summary: "A continuous linear operator T from a Banach space X to a normed space Y has a bounded two-sided inverse if and only if its Banach adjoint T* does, in which case (T*)^{-1} = (T^{-1})*."
tags: ["analysis", "functional-analysis", "banach-spaces", "adjoints"]
aliases: ["Friedman Theorem 4.13.4"]
lean: ["AnalysisBase.FunctionalAnalysis.bounded_inverse_iff_adjoint_bounded_inverse"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.AdjointComplements"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, let $X$ be a Banach space over $\mathbb{K}$, let $Y$ be a normed linear space over $\mathbb{K}$, and let $T : X \to Y$ be a continuous linear operator with Banach adjoint $T^* : Y^* \to X^*$. Then:
- there exists a continuous linear operator $S : Y \to X$ with $S \circ T = \mathrm{id}_X$ and $T \circ S = \mathrm{id}_Y$ if and only if there exists a continuous linear operator $R : X^* \to Y^*$ with $R \circ T^* = \mathrm{id}_{Y^*}$ and $T^* \circ R = \mathrm{id}_{X^*}$;
- whenever $S : Y \to X$ satisfies $S \circ T = \mathrm{id}_X$ and $T \circ S = \mathrm{id}_Y$, a continuous linear operator $R : X^* \to Y^*$ satisfies $R \circ T^* = \mathrm{id}_{Y^*}$ and $T^* \circ R = \mathrm{id}_{X^*}$ if and only if $R = S^*$.

## Why it matters

This characterizes bounded invertibility completely through the adjoint operator (without needing completeness of $Y$) and shows that taking Banach adjoints commutes with taking bounded inverses.

## Proof idea

By contravariant functoriality $(B \circ A)^* = A^* \circ B^*$, a bounded two-sided inverse $S$ of $T$ immediately yields the two-sided inverse $S^*$ of $T^*$, which is unique by algebra. Conversely, if $R$ is a two-sided inverse of $T^*$, then $R^* \circ T^{**} = \mathrm{id}_{X^{**}}$; combined with $T^{**} \circ \kappa_X = \kappa_Y \circ T$ and isometry of $\kappa_X, \kappa_Y$, this gives $\|x\| \le \|R^*\| \|T x\|$, so $T$ is injective with closed range (using completeness of $X$). Injectivity of $T^*$ and Hahn–Banach then force $T$ to be surjective, and the lower bound makes its algebraic inverse continuous.

## Fidelity

This is Friedman (1982), *Foundations of Modern Analysis*, Theorem 4.13.4, printed p. 173 (key `friedmanFoundationsModernAnalysis1982` in `bibliography/proposed.bib`). Two-sided bounded inverses are stated explicitly with `S : Y →L[𝕜] X` and `R : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y` rather than a totalized inverse function, and completeness is assumed only on $X$ (`[CompleteSpace X]`), matching Friedman. Vacuity check: holds for any `T : X →L[𝕜] Y` with `[CompleteSpace X]`, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.AdjointComplements`

**Lean:** `AnalysisBase.FunctionalAnalysis.bounded_inverse_iff_adjoint_bounded_inverse`, in `AnalysisBase.FunctionalAnalysis.AdjointComplements`

```lean
AnalysisBase.FunctionalAnalysis.bounded_inverse_iff_adjoint_bounded_inverse.{u_1, u_2, u_3}
  {𝕜 : Type u_1} {X : Type u_2} {Y : Type u_3} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y) :
  ((∃ S, S ∘SL T = ContinuousLinearMap.id 𝕜 X ∧ T ∘SL S = ContinuousLinearMap.id 𝕜 Y) ↔
      ∃ R,
        R ∘SL ContinuousLinearMap.precomp 𝕜 T = ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 Y) ∧
          ContinuousLinearMap.precomp 𝕜 T ∘SL R = ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X)) ∧
    ∀ (S : Y →L[𝕜] X) (R : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y),
      S ∘SL T = ContinuousLinearMap.id 𝕜 X →
        T ∘SL S = ContinuousLinearMap.id 𝕜 Y →
          (R ∘SL ContinuousLinearMap.precomp 𝕜 T = ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 Y) ∧
              ContinuousLinearMap.precomp 𝕜 T ∘SL R = ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) ↔
            R = ContinuousLinearMap.precomp 𝕜 S)
```

**Proof record:** [[Bounded-Inverse-Iff-Adjoint-Bounded-Inverse.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
