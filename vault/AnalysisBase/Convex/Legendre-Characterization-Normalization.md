---
type: "theorem"
title: "Normalization of the delta-type representation"
summary: "Under the representation of Lemma C.3, B is symmetric, c1 = 1 and v0 = v1, so T phi (x) = phi*(Bx + v0) + v0.x + c0."
tags: ["analysis", "convexity", "legendre-transform"]
aliases: []
lean: ["AnalysisBase.Convex.orderReversingInvolution_symm_of_deltaFn_rep"]
challenge: "Challenges.AnalysisBase.Convex.LegendreCharacterization"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $T$ be an [[Order-Reversing-Involution]] of $\mathrm{Cvx}(\mathbb{R}^n)$, and suppose there are $c_0 \in \mathbb{R}$, $c_1 > 0$, an invertible real $n \times n$ matrix $B$ and $v_0, v_1 \in \mathbb{R}^n$ with
$$
T(D_z + c)(x) = (Bz + v_1) \cdot x + v_0 \cdot z - c_1 c + c_0 \qquad \text{for all } z, x \in \mathbb{R}^n,\ c \in \mathbb{R},
$$
where $D_z + c$ is as in [[Delta-And-Affine-Functions]]. Then $B^T = B$, $c_1 = 1$ and $v_0 = v_1$, and for every $\phi \in \mathrm{Cvx}(\mathbb{R}^n)$ ([[Legendre-Characterization-Class]]) and every $x$,
$$
(T\phi)(x) = \phi^*(Bx + v_0) + v_0 \cdot x + c_0,
$$
with $\phi^*$ the [[Euclidean-Legendre-Transform]].

## Why it matters

Together with [[Legendre-Characterization-Delta-Representation]] it gives [[Legendre-Transform-Characterization]] at once.

## Proof idea

By [[Legendre-Characterization-From-Delta-Representation]], $T$ is a scaled and shifted Legendre transform. Applying it to the constants $\phi \equiv C$, whose transforms are delta-type functions at one point, and using $T(T\phi) = \phi$, gives an identity affine in $x$ and in $C$ whose coefficients force $c_1 = 1$ and $v_1 = B(B^T)^{-1} v_0$. Applying $T(T\phi) = \phi$ once more forces $(B^T)^{-1}B = I$, so $B$ is symmetric and $v_0 = v_1$.

## Fidelity

Tran (2021), Lemma C.4, `appendix-L-characterization.tex`, lines 133–143, proof lines 145–170. The statement is the book's, on the corrected class (misprint 34, finding `TRAN-APP-C-CVX-CLASS`).

Vacuity check: satisfiable by the Legendre transform with $B = I$, $c_1 = 1$, $v_0 = v_1 = 0$, $c_0 = 0$. No derivative, integral or division appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.LegendreCharacterization`

**Lean:** `AnalysisBase.Convex.orderReversingInvolution_symm_of_deltaFn_rep`, in `AnalysisBase.Convex.LegendreCharacterizationLemmas.AffineRepresentation`

```lean
AnalysisBase.Convex.orderReversingInvolution_symm_of_deltaFn_rep {n : ℕ}
  {T : (EuclideanSpace ℝ (Fin n) → EReal) → EuclideanSpace ℝ (Fin n) → EReal}
  (hT : AnalysisBase.Convex.IsOrderReversingInvolution T) {c₀ c₁ : ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
  {v₀ v₁ : EuclideanSpace ℝ (Fin n)} (hc₁ : 0 < c₁) (hB : IsUnit B.det)
  (hrep :
    ∀ (z : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      T (AnalysisBase.Convex.deltaFn z c) x =
        ↑(inner ℝ (AnalysisBase.Convex.matMulVec B z + v₁) x + inner ℝ v₀ z - c₁ * c + c₀)) :
  B.transpose = B ∧
    c₁ = 1 ∧
      v₀ = v₁ ∧
        ∀ {φ : EuclideanSpace ℝ (Fin n) → EReal},
          φ ∈ AnalysisBase.Convex.CvxClass n →
            ∀ (x : EuclideanSpace ℝ (Fin n)),
              T φ x =
                AnalysisBase.Convex.euclideanLegendre φ (AnalysisBase.Convex.matMulVec B x + v₀) +
                  ↑(inner ℝ v₀ x + c₀)
```

**Proof record:** [[Legendre-Characterization-Normalization.proof]]

## Lean dependencies

- [[Delta-And-Affine-Functions]]
- [[Euclidean-Legendre-Transform]]
- [[Legendre-Characterization-Class]]
- [[Order-Reversing-Involution]]
<!-- generated:end -->
