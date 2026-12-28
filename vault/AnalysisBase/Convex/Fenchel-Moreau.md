---
type: "theorem"
title: "The Fenchel--Moreau theorem"
summary: "A function with closed convex epigraph and no value minus infinity is the supremum of its continuous affine minorants."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.eq_iSup_affine_minorants"]
challenge: "Challenges.AnalysisBase.Convex.Duality"
task: "FENCHEL-MOREAU"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, and let $f : X \to (-\infty, \infty]$ have a closed convex epigraph $\{(x, t) \in X \times \mathbb{R} : f(x) \le t\}$. Then for every $x$, $f(x)$ is the supremum of $\varphi(x) + c$ over continuous linear $\varphi$ and reals $c$ with $\varphi + c \le f$ everywhere.

## Why it matters

It's biconjugation stated without the conjugate, and it underlies Fenchel–Rockafellar duality, which the Gomes–Ricciardi paper uses.

## Proof idea

If $f(x) > t$, separate $(x, t)$ from the closed convex epigraph by a continuous functional on $X \times \mathbb{R}$; handle a vertical separating hyperplane by combining it with an affine minorant obtained at a point of the domain.

## Fidelity

This is Brezis (2011), Theorem 1.11, printed p. 13, which is stated with $f^{**} = f$ for proper convex lower semicontinuous $f$. Here the conjugate isn't defined: the supremum of affine minorants is $f^{**}$ by definition, so the content is the same and no new definition needs approval. A closed epigraph is lower semicontinuity. Excluding the value $-\infty$ and allowing $f \equiv +\infty$ covers Brezis's proper case, where both sides are $+\infty$ for the constant $+\infty$. The lecture notes registered as `ConvexDualityLecture` prove it too, in their section on biconjugation, including vertical separators; those notes were prepared with ChatGPT, so Brezis is the cited source.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Duality`

**Lean:** `AnalysisBase.Convex.eq_iSup_affine_minorants`, in `AnalysisBase.Convex.Duality`

```lean
AnalysisBase.Convex.eq_iSup_affine_minorants.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {f : X → EReal} (hconv : Convex ℝ {p | f p.1 ≤ ↑p.2})
  (hclosed : IsClosed {p | f p.1 ≤ ↑p.2}) (hbot : ∀ (x : X), f x ≠ ⊥) (x : X) :
  f x = ⨆ φ, ⨆ c, ⨆ (_ : ∀ (y : X), ↑(φ y + c) ≤ f y), ↑(φ x + c)
```

**Proof record:** [[Fenchel-Moreau.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
