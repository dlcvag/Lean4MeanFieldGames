---
type: "theorem"
title: "Derivative of a left inverse of a locally Lipschitz map"
summary: "If f and g are locally Lipschitz maps of R^n and g(f(x)) = x on a set Y, then at almost every point of Y both are differentiable and Dg(f(x)) Df(x) is the identity."
tags: ["analysis", "geometric-measure", "lipschitz", "differentiability"]
aliases: []
lean: ["AnalysisBase.GeometricMeasure.ae_fderiv_comp_eq_id_of_locallyLipschitz"]
challenge: "Challenges.AnalysisBase.GeometricMeasure.LipschitzInverseDerivative"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and let $f, g : \mathbb{R}^n \to \mathbb{R}^n$ be locally Lipschitz continuous, that is, every point has a neighbourhood on which the map is Lipschitz. Put
$$
Y := \{x \in \mathbb{R}^n : g(f(x)) = x\}.
$$
Then for $\mathcal{L}^n$-almost every $x \in Y$ (that is, for Lebesgue measure restricted to $Y$): $f$ is Fréchet differentiable at $x$, $g$ is Fréchet differentiable at $f(x)$, and
$$
Dg(f(x))\, Df(x) = I,
$$
where $I$ is the identity map of $\mathbb{R}^n$.

## Why it matters

This is the second half of the book's "differentiability on level sets" theorem (the first half is [[Lipschitz-Derivative-Zero-Set]]). It is used in the proof of Lemma 3.6, where $g \circ f = \mathrm{id}$ on a set, with $f$ a Lipschitz map and $g$ a Lipschitz extension of a local inverse, and gives that the Jacobians of $f$ and $g$ multiply to $1$ almost everywhere there. That lemma in turn leads to the area formula and the coarea formula for Lipschitz maps.

## Proof idea

The route is the book's. Let $A$ be the set where $f$ is differentiable and $B$ the set where $g$ is. By Rademacher's theorem (here the library's `ae_differentiableAt_of_locallyLipschitz`, made public for this) $\mathbb{R}^n \setminus A$ and $\mathbb{R}^n \setminus B$ are null. If $x \in Y$ but $f(x) \notin B$, then $x = g(f(x)) \in g(\mathbb{R}^n \setminus B)$, so $Y \setminus (A \cap f^{-1}(B)) \subseteq (\mathbb{R}^n \setminus A) \cup g(\mathbb{R}^n \setminus B)$. The second set is null because a locally Lipschitz map $\mathbb{R}^n \to \mathbb{R}^n$ sends null sets to null sets. The book uses this without proving it. The Lean proof proves it (`volume_image_eq_zero_of_locallyLipschitz`): cover $\mathbb{R}^n$ by countably many neighbourhoods on which $g$ is Lipschitz and apply TauCeti's result that a Lipschitz map $\mathbb{R}^n \to \mathbb{R}^m$, $n \le m$, has a null image of a null set, restated in `AnalysisBase/Interface/GeometricMeasure/LipschitzNull`. At a point of $Y$ where both derivatives exist, the chain rule gives $D(g \circ f)(x) = Dg(f(x))Df(x)$. Finally $g \circ f - \mathrm{id}$ is locally Lipschitz and vanishes on $Y$, which is exactly its zero set, so by [[Lipschitz-Derivative-Zero-Set]] (Theorem 3.3(i)) its derivative $Dg(f(x))Df(x) - I$ is $0$ almost everywhere on $Y$. The set $Y$ is closed, hence measurable, which lets the three almost-everywhere statements be combined for the restricted measure.

## Fidelity

This is Evans and Gariepy (2015), Theorem 3.3(ii), printed p. 107, with its proof on p. 108. The hypotheses are the book's word for word: $f, g : \mathbb{R}^n \to \mathbb{R}^n$ locally Lipschitz continuous, and $Y = \{x \mid g(f(x)) = x\}$. The differences:

- **Differentiability is part of the conclusion.** The book writes only $Dg(f(x))Df(x) = I$ for $\mathcal{L}^n$-a.e. $x \in Y$, tacitly meaning that both derivatives exist. In Lean `fderiv` is $0$ where a map is not differentiable. For $n \ge 1$ the identity $Dg(f(x))Df(x) = I$ then fails, so it already implies that both derivatives exist. The statement asserts `DifferentiableAt` for $f$ at $x$ and for $g$ at $f(x)$ explicitly, so that a reader does not have to make this argument.
- **Derivative.** $Df(x)$ is the Fréchet derivative (`fderiv`), a continuous linear map, which on $\mathbb{R}^n$ is the book's Jacobian matrix.
- **Locally Lipschitz.** Mathlib's `LocallyLipschitz` (a Lipschitz neighbourhood at each point), which on $\mathbb{R}^n$ is equivalent to the book's Lipschitz continuity on each compact set (Definition 3.1(iii), printed p. 102).
- **Almost everywhere on $Y$** is `volume.restrict {x | g (f x) = x}`, which is the statement for $\mathcal{L}^n$-almost every $x \in Y$ because $Y$ is closed.
- **The proof of null images** is supplied in Lean, where the book leaves it to the reader (see Proof idea).

No misprint was found in this theorem or its proof. Vacuity check: the statement is not vacuous. For $f = g = \mathrm{id}$ we get $Y = \mathbb{R}^n$ and the conclusion says that $\mathrm{id}$ is differentiable with derivative $I$ everywhere. The conclusion contains no integral, and differentiability is asserted rather than assumed.

## References

- [@evansgariepy2015, Theorem 3.3(ii), p. 107] exact: stated there as here, with differentiability of $f$ at $x$ and of $g$ at $f(x)$ made explicit in the conclusion, $Df$ read as the Fréchet derivative, and local Lipschitz continuity as Mathlib's `LocallyLipschitz`. Anchor: "Differentiability on level sets".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.GeometricMeasure.LipschitzInverseDerivative`

**Lean:** `AnalysisBase.GeometricMeasure.ae_fderiv_comp_eq_id_of_locallyLipschitz`, in `AnalysisBase.GeometricMeasure.LipschitzInverseDerivative`

```lean
AnalysisBase.GeometricMeasure.ae_fderiv_comp_eq_id_of_locallyLipschitz {n : ℕ}
  {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : LocallyLipschitz f)
  (hg : LocallyLipschitz g) :
  ∀ᵐ (x : EuclideanSpace ℝ (Fin n)) ∂MeasureTheory.volume.restrict {x | g (f x) = x},
    DifferentiableAt ℝ f x ∧
      DifferentiableAt ℝ g (f x) ∧
        fderiv ℝ g (f x) ∘SL fderiv ℝ f x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
```

**Proof record:** [[Lipschitz-Left-Inverse-Derivative.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
