---
type: "theorem"
title: "An order-reversing involution is determined by its action on delta-type functions"
summary: "If an order-reversing involution sends D_z + c to the affine function (Bz + v1).x + v0.z - c1 c + c0, with c1 > 0 and B invertible, then it acts on every member of Cvx(R^n) by a scaled and shifted Legendre transform."
tags: ["analysis", "convexity", "legendre-transform"]
aliases: []
lean: ["AnalysisBase.Convex.orderReversingInvolution_of_deltaFn_rep"]
challenge: "Challenges.AnalysisBase.Convex.LegendreCharacterization"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $T$ be an [[Order-Reversing-Involution]] of $\mathrm{Cvx}(\mathbb{R}^n)$. Suppose there are $c_0 \in \mathbb{R}$, $c_1 > 0$, an invertible real $n \times n$ matrix $B$ and $v_0, v_1 \in \mathbb{R}^n$ such that, for all $z, x \in \mathbb{R}^n$ and $c \in \mathbb{R}$, with $D_z + c$ as in [[Delta-And-Affine-Functions]],
$$
T(D_z + c)(x) = (Bz + v_1) \cdot x + v_0 \cdot z - c_1 c + c_0 .
$$
Then for every $\phi \in \mathrm{Cvx}(\mathbb{R}^n)$ ([[Legendre-Characterization-Class]]) and every $x \in \mathbb{R}^n$,
$$
(T\phi)(x) = c_1\, \phi^*\bigl(c_1^{-1} B^{T} x + c_1^{-1} v_0\bigr) + v_1 \cdot x + c_0,
$$
with $\phi^*$ the [[Euclidean-Legendre-Transform]].

## Why it matters

It turns the description of $T$ on delta-type functions, which Proposition C.5 provides ([[Legendre-Characterization-Delta-Representation]]), into a formula for $T$ on the whole class.

## Proof idea

Every $\phi$ in the class is the convex envelope of the infimum of the functions $D_y + \phi(y)$ over the points $y$ where $\phi$ is finite. By [[Order-Reversing-Involution-Lattice-Identities]], $T\phi$ is the supremum of the affine functions $T(D_y + \phi(y))$, and that supremum is the stated scaled Legendre transform. The constant functions $\pm\infty$ are handled separately.

## Fidelity

Tran (2021), Lemma C.3, `appendix-L-characterization.tex`, lines 104–114, proof lines 116–129, with $\bar B = B^T / c_1$ and $\bar v_0 = v_0 / c_1$.

Differences: the class is the corrected one (misprint 34). The product $c_1 \phi^*(\cdot)$ is in $[-\infty, +\infty]$ with $c_1 > 0$ cast to it, so it is the book's value also where $\phi^* = \pm\infty$. The invertibility of $B$ is a hypothesis, as in the book, though the proof does not use it.

Vacuity check: the hypotheses are satisfiable: the Legendre transform satisfies them with $B = I$, $c_1 = 1$, $v_0 = v_1 = 0$, $c_0 = 0$, since $(D_z + c)^*(x) = z \cdot x - c$. No derivative, integral or division appears; the supremum defining $\phi^*$ is always defined.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.LegendreCharacterization`

**Lean:** `AnalysisBase.Convex.orderReversingInvolution_of_deltaFn_rep`, in `AnalysisBase.Convex.LegendreCharacterizationLemmas.AffineRepresentation`

```lean
AnalysisBase.Convex.orderReversingInvolution_of_deltaFn_rep {n : ℕ}
  {T : (EuclideanSpace ℝ (Fin n) → EReal) → EuclideanSpace ℝ (Fin n) → EReal}
  (hT : AnalysisBase.Convex.IsOrderReversingInvolution T) {c₀ c₁ : ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
  {v₀ v₁ : EuclideanSpace ℝ (Fin n)} (hc₁ : 0 < c₁) (_hB : IsUnit B.det)
  (hrep :
    ∀ (z : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      T (AnalysisBase.Convex.deltaFn z c) x =
        ↑(inner ℝ (AnalysisBase.Convex.matMulVec B z + v₁) x + inner ℝ v₀ z - c₁ * c + c₀))
  {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : φ ∈ AnalysisBase.Convex.CvxClass n)
  (x : EuclideanSpace ℝ (Fin n)) :
  T φ x =
    ↑c₁ *
        AnalysisBase.Convex.euclideanLegendre φ
          (AnalysisBase.Convex.matMulVec (c₁⁻¹ • B.transpose) x + c₁⁻¹ • v₀) +
      ↑(inner ℝ v₁ x + c₀)
```

**Proof record:** [[Legendre-Characterization-From-Delta-Representation.proof]]

## Lean dependencies

- [[Delta-And-Affine-Functions]]
- [[Euclidean-Legendre-Transform]]
- [[Legendre-Characterization-Class]]
- [[Order-Reversing-Involution]]
<!-- generated:end -->
