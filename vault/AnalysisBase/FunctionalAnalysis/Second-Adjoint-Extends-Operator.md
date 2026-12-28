---
type: "theorem"
title: "Second Adjoint Extends a Continuous Linear Operator"
summary: "The second Banach adjoint T** extends T along the canonical bidual embeddings, and when the domain X is reflexive every element of X** corresponds uniquely to an element of X with range(T**) = kappa_Y(range(T))."
tags: ["analysis", "functional-analysis", "adjoints", "reflexivity"]
aliases: ["Friedman Theorem 4.13.3"]
lean: ["AnalysisBase.FunctionalAnalysis.second_adjoint_extends"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.AdjointComplements"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, let $X$ and $Y$ be normed linear spaces over $\mathbb{K}$ with canonical bidual embeddings $\kappa_X : X \to X^{**}$ and $\kappa_Y : Y \to Y^{**}$, and let $T : X \to Y$ be a continuous linear operator with Banach adjoint $T^* : Y^* \to X^*$ and second adjoint $T^{**} : X^{**} \to Y^{**}$. Then:
- $T^{**} \circ \kappa_X = \kappa_Y \circ T$;
- if $X$ is reflexive ($\kappa_X$ is surjective), then for every $\Phi \in X^{**}$ there exists a unique $x \in X$ such that $\kappa_X(x) = \Phi$ and $T^{**}(\Phi) = \kappa_Y(T x)$, and $\operatorname{range}(T^{**}) = \kappa_Y(\operatorname{range}(T))$.

## Why it matters

This commutation identity embeds $T$ inside $T^{**}$, allowing properties of $T^*$ and $T^{**}$ (such as invertibility or compactness) to be pulled back directly to $T$.

## Proof idea

Evaluating $(T^{**}(\kappa_X x))(y') = (\kappa_X x)(T^* y') = y'(T x) = (\kappa_Y(T x))(y')$ gives $T^{**} \circ \kappa_X = \kappa_Y \circ T$ by definition. When $\kappa_X$ is surjective, injectivity of the isometric embedding $\kappa_X$ yields a unique preimage $x$ for each $\Phi \in X^{**}$, and the commutation identity gives both the pointwise formula and the range equality.

## Fidelity

This is Friedman (1982), *Foundations of Modern Analysis*, Theorem 4.13.3, printed p. 172 (key `friedmanFoundationsModernAnalysis1982` in `bibliography/proposed.bib`). Because $X$ and $X^{**}$ (and $Y$ and $Y^{**}$) are distinct types in Lean, Friedman's extension wording is expressed as $T^{**} \circ \kappa_X = \kappa_Y \circ T$, and his reflexive equality $T^{**} = T$ is stated via unique preimages under $\kappa_X$ and $\operatorname{range}(T^{**}) = \kappa_Y(\operatorname{range}(T))$. Vacuity check: holds for any continuous linear map $T : X \to_L Y$ over `RCLike 𝕜`, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.AdjointComplements`

**Lean:** `AnalysisBase.FunctionalAnalysis.second_adjoint_extends`, in `AnalysisBase.FunctionalAnalysis.AdjointComplements`

```lean
AnalysisBase.FunctionalAnalysis.second_adjoint_extends.{u_1, u_2, u_3} {𝕜 : Type u_1} {X : Type u_2}
  {Y : Type u_3} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y]
  [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y) :
  ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 T) ∘SL
        NormedSpace.inclusionInDoubleDual 𝕜 X =
      NormedSpace.inclusionInDoubleDual 𝕜 Y ∘SL T ∧
    (Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual 𝕜 X) →
      (∀ (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)),
          ∃! x,
            (NormedSpace.inclusionInDoubleDual 𝕜 X) x = Φ ∧
              (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 T)) Φ =
                (NormedSpace.inclusionInDoubleDual 𝕜 Y) (T x)) ∧
        Set.range ⇑(ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 T)) =
          ⇑(NormedSpace.inclusionInDoubleDual 𝕜 Y) '' Set.range ⇑T)
```

**Proof record:** [[Second-Adjoint-Extends-Operator.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
