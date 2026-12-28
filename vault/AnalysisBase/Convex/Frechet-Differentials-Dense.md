---
type: "theorem"
title: "Density of the points with a nonempty Fréchet differential"
summary: "For a function continuous on an open set Ω in Euclidean space, the points of Ω where D⁺ is nonempty are dense in Ω, and likewise for D⁻."
tags: ["analysis", "convex-analysis", "viscosity-solutions"]
aliases: []
lean: ["AnalysisBase.Convex.subset_closure_frechetSuperdiff_nonempty", "AnalysisBase.Convex.subset_closure_frechetSubdiff_nonempty", "AnalysisBase.Convex.nonempty_frechetSuperdiff_nonempty", "AnalysisBase.Convex.nonempty_frechetSubdiff_nonempty"]
challenge: "Challenges.AnalysisBase.Convex.FrechetDifferentialsDensity"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$, let $\Omega \subseteq \mathbb{R}^n$ be open, and let $f : \mathbb{R}^n \to \mathbb{R}$ be continuous on $\Omega$.
1. $\Omega \subseteq \overline{\{ x \in \Omega : D^+f(x) \ne \emptyset \}}$, i.e. the set of points of $\Omega$ with a nonempty [[Frechet-Superdifferential]] is dense in $\Omega$.
2. The same for the [[Frechet-Subdifferential]]: $\Omega \subseteq \overline{\{ x \in \Omega : D^-f(x) \ne \emptyset \}}$.
3. If moreover $\Omega$ is nonempty, there is a point $x \in \Omega$ with $D^+f(x) \ne \emptyset$.
4. If moreover $\Omega$ is nonempty, there is a point $x \in \Omega$ with $D^-f(x) \ne \emptyset$.

## Why it matters

It shows that the one-sided differentials carry information on a dense set, so a viscosity test cannot be passed vacuously on a large part of the domain, and it is the basis for statements such as [[Bounded-Supergradients-Lipschitz]].

## Proof idea

Fix $x_0 \in \Omega$ and $\varepsilon > 0$ with the closed ball of radius $\varepsilon$ around $x_0$ inside $\Omega$. The barrier $\phi(y) = (\varepsilon^2 - \lVert y - x_0 \rVert^2)^{-1}$ blows up at the boundary of the ball, so the continuous function $f - \phi$ attains its maximum over the open ball at an interior point $y$. At $y$ the function $\phi$ is smooth and touches $f$ from above, so $\nabla\phi(y) \in D^+f(y)$. Since $\varepsilon$ is arbitrary, such points are dense, and the subdifferential case is the same with a minimum. Items 3 and 4 follow from density by taking a point of $\Omega$.

## Fidelity

Tran (2021), Proposition 1.10(d), `chapter1-HJ.tex`, lines 491–507, proof lines 541–555 and line 504. Differences:

- The book says the two sets are nonempty and in fact dense in $\Omega$, with $f : \Omega \to \mathbb{R}$ continuous. The Lean has $f$ defined on all of $\mathbb{R}^n$ and continuous on $\Omega$ only.
- Nonemptiness needs $\Omega \ne \emptyset$, which the book leaves implicit and the Lean assumes in items 3 and 4 (misprint row 24 in `paper_registry/misprints/Tran2021.md`). Density in items 1 and 2 holds with no such assumption.
- The conclusion is split into four declarations.

Vacuity check: the hypotheses are satisfiable, for example $\Omega$ the unit ball and $f \equiv 0$ (where every point has $0 \in D^\pm f$). The conclusions are statements about the sets $D^\pm f(x)$ being nonempty, which are membership statements of an $\varepsilon$-predicate and use no derivative, integral, infimum, supremum or division, so no junk value occurs. For $n = 0$ the space is a point and everything holds trivially.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.FrechetDifferentialsDensity`

**Lean:** `AnalysisBase.Convex.subset_closure_frechetSuperdiff_nonempty`, in `AnalysisBase.Convex.FrechetDifferentialsDensity`

```lean
AnalysisBase.Convex.subset_closure_frechetSuperdiff_nonempty {n : ℕ}
  {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
  (hf : ContinuousOn f Ω) :
  Ω ⊆ closure {x | x ∈ Ω ∧ (AnalysisBase.Convex.frechetSuperdiff f x).Nonempty}
```

**Proof record:** [[Frechet-Differentials-Dense.proof]]

## Lean dependencies

- [[Frechet-Subdifferential]]
- [[Frechet-Superdifferential]]
<!-- generated:end -->
