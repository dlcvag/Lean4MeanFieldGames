---
type: "theorem"
title: "Fundamental theorem of affine geometry"
summary: "For m >= 2, an injective map of R^m that maps every straight line onto a straight line is affine: G(x) = G(0) + Bx with B invertible."
tags: ["analysis", "geometry", "affine"]
aliases: []
lean: ["AnalysisBase.Convex.exists_isUnit_matrix_of_injective_image_line", "AnalysisBase.Convex.exists_affineEquiv_euclidean_of_injective_image_line", "AnalysisBase.Convex.exists_affineEquiv_of_injective_image_line"]
challenge: "Challenges.AnalysisBase.Convex.LegendreCharacterization"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---
## Statement

Let $V$ be a finite-dimensional real vector space of dimension at least $2$, and let $G : V \to V$ be injective and map every straight line onto a straight line: for all $x \ne y$ there are $a \ne b$ with $G(\{x + t(y - x) : t \in \mathbb{R}\}) = \{a + t(b - a) : t \in \mathbb{R}\}$. Then $G$ is an affine bijection of $V$.

In particular, for $m \ge 2$ and $V = \mathbb{R}^m$, there is a real $m \times m$ matrix $B$ with nonzero determinant such that $G(x) = G(0) + Bx$ for every $x \in \mathbb{R}^m$.

## Why it matters

It is the step of the characterization of the Legendre transform that turns the combinatorial fact that the parameter maps $G_1, G_2$ preserve lines into their affinity ([[Legendre-Characterization-Delta-Representation]]).

## Proof idea

After a translation $G(0) = 0$. A map that sends lines onto lines sends parallel lines to parallel lines, since two disjoint coplanar lines have disjoint images in a common plane. Parallelograms are then preserved, so $G$ is additive. Additivity and the preservation of lines through $0$ make $G(tx) = \sigma(t) G(x)$ for a map $\sigma$ of $\mathbb{R}$ that is additive and multiplicative, hence the identity, since the only ring endomorphism of $\mathbb{R}$ is the identity; so $G$ is linear. Injectivity gives invertibility.

## Fidelity

Tran (2021), Lemma C.9, `appendix-L-characterization.tex`, lines 301–308. The book states it without proof and refers to Artstein-Avidan and Milman; the Lean proves it, following the classical argument (Berger, *Geometry I*).

Differences: the book says "maps all straight lines to straight lines"; the Lean hypothesis is that the image of every line *is* a line, the form the book uses (Lemma C.8 gives the image of a segment as a segment, so the image of a line is a line). The Lean also states the theorem on any finite-dimensional real vector space, and with an affine equivalence in place of a matrix. The matrix $B$ acts on $\mathbb{R}^m$ through `EuclideanSpace.equiv`, and "invertible" is that $\det B$ is a unit.

Vacuity check: the hypotheses are satisfiable (the identity, or any affine bijection) and the dimension condition is necessary: in dimension 1 every injective map sends the line onto its image, which need not be a line, and an injective non-affine map of $\mathbb{R}$ onto $\mathbb{R}$ such as $x \mapsto x^3$ maps the only line onto itself. No derivative, integral or division appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.LegendreCharacterization`

**Lean:** `AnalysisBase.Convex.exists_isUnit_matrix_of_injective_image_line`, in `AnalysisBase.Convex.AffineCollineation`

```lean
AnalysisBase.Convex.exists_isUnit_matrix_of_injective_image_line {m : ℕ} (hm : 2 ≤ m)
  {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hG_inj : Function.Injective G)
  (hG_line :
    ∀ (x y : EuclideanSpace ℝ (Fin m)),
      x ≠ y → ∃ a b, a ≠ b ∧ G '' ↑line[ℝ, x, y] = ↑line[ℝ, a, b]) :
  ∃ B,
    IsUnit B.det ∧
      ∀ (x : EuclideanSpace ℝ (Fin m)),
        G x =
          G 0 +
            (EuclideanSpace.equiv (Fin m) ℝ).symm (B.mulVec ((EuclideanSpace.equiv (Fin m) ℝ) x))
```

**Proof record:** [[Fundamental-Theorem-Affine-Geometry.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
