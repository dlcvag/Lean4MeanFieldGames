---
type: "definition"
title: "Gradient of a scalar function at a point"
summary: "Riesz representation of the Fréchet derivative of a scalar-valued function on a Hilbert space."
tags: ["analysis", "calculus"]
aliases: []
lean: ["HasGradientAt"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $F$ be a complete inner product space (Hilbert space) over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. A scalar function $f : F \to \mathbb{K}$ has gradient $f' \in F$ at $x \in F$ (*HasGradientAt* $f\; f'\; x$) if $f$ is Fréchet differentiable at $x$ with Fréchet derivative equal to the continuous linear functional $v \mapsto \langle f', v \rangle_{\mathbb{K}}$; equivalently,
$$
f(x') = f(x) + \langle f', x' - x \rangle_{\mathbb{K}} + o(\|x' - x\|) \quad \text{as } x' \to x.
$$

## Why it matters

Used in [[AestronglyMeasurable-Gradient-Sections]] to state pointwise differentiability in the spatial variable of a Carathéodory integrand and prove strong measurability of its gradient sections.

## Behaviour

- `HasGradientAt f f' x` is a proposition (`Prop`), not a function returning a default value; when $f$ is differentiable at $x$, the vector $f'$ is unique.
- Requires `[CompleteSpace F]` in its typeclass signature because it uses the Riesz isomorphism `InnerProductSpace.toDual 𝕜 F`.

## Fidelity

Matches the standard Hilbert-space definition of the gradient via the Riesz representation theorem. On Euclidean space `EuclideanSpace ℝ (Fin d)`, `HasGradientAt f g x` means $DF(x)(v) = \langle g, v \rangle$.

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `HasGradientAt`, in `Mathlib.Analysis.Calculus.Gradient.Basic`

```lean
HasGradientAt.{u_1, u_2} {𝕜 : Type u_1} {F : Type u_2} [RCLike 𝕜] [NormedAddCommGroup F]
  [InnerProductSpace 𝕜 F] [CompleteSpace F] (f : F → 𝕜) (f' x : F) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
