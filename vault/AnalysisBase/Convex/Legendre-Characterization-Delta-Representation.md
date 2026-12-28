---
type: "theorem"
title: "The action of an order-reversing involution on delta-type functions"
summary: "For n >= 1, an order-reversing involution of Cvx(R^n) sends D_z + c to the affine function x mapsto (Bz + v1).x + v0.z - c1 c + c0, for some c0, c1 > 0, invertible B, v0 and v1."
tags: ["analysis", "convexity", "legendre-transform"]
aliases: []
lean: ["AnalysisBase.Convex.orderReversingInvolution_deltaFn_affine_rep"]
challenge: "Challenges.AnalysisBase.Convex.LegendreCharacterization"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $n \ge 1$ and let $T$ be an [[Order-Reversing-Involution]] of $\mathrm{Cvx}(\mathbb{R}^n)$ ([[Legendre-Characterization-Class]]). There are $c_0 \in \mathbb{R}$, $c_1 > 0$, an invertible real $n \times n$ matrix $B$ and $v_0, v_1 \in \mathbb{R}^n$ such that, for all $z, x \in \mathbb{R}^n$ and $c \in \mathbb{R}$, with $D_z + c$ as in [[Delta-And-Affine-Functions]] and $Bz$ as in [[Euclidean-Legendre-Transform]],
$$
T(D_z + c)(x) = (Bz + v_1) \cdot x + v_0 \cdot z - c_1 c + c_0 .
$$

## Why it matters

It is the hypothesis of [[Legendre-Characterization-From-Delta-Representation]] and [[Legendre-Characterization-Normalization]], so with them it proves [[Legendre-Transform-Characterization]].

## Proof idea

By [[Order-Reversing-Involution-Delta-Affine]], $T$ induces a bijection $G_1$ of $\mathbb{R}^{n+1}$ by $T(D_z + c) = l_a + s$. Lemma C.8 shows that $G_1$ maps segments onto segments, hence lines onto lines, and since $n + 1 \ge 2$ the fundamental theorem of affine geometry ([[Fundamental-Theorem-Affine-Geometry]]) makes $G_1$ affine. Order reversal, applied to $D_z + c$ and $D_z + c'$ with $c < c'$, shows that the $c$-coefficient is negative and that the $c$-direction is not mixed with the others, which gives the stated form with $c_1 > 0$ and $B$ invertible.

## Fidelity

Tran (2021), Proposition C.5, `appendix-L-characterization.tex`, lines 179–182, with the equation `eq: veri Legendre transform` (lines 174–177); proof lines 314–340, which uses Lemmas C.6, C.8 and C.9.

Differences: the hypothesis $n \ge 1$ is explicit. For $n = 0$ the book's $\mathbb{R}^{n+1} = \mathbb{R}$, where Lemma C.9 (which needs dimension at least 2) does not apply, and the conclusion of Theorem C.1 fails then (see [[Legendre-Transform-Characterization]]). The class is the corrected one (misprint 34). Lemma C.8 has no note: its maps $G_1, G_2$ are defined in the library by choice from the proof of Lemma C.6 and cannot be specification.

Vacuity check: satisfiable by the Legendre transform ($B = I$, $c_1 = 1$, $v_0 = v_1 = 0$, $c_0 = 0$). No derivative, integral or division appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.LegendreCharacterization`

**Lean:** `AnalysisBase.Convex.orderReversingInvolution_deltaFn_affine_rep`, in `AnalysisBase.Convex.LegendreCharacterizationLemmas.AffineRepresentation`

```lean
AnalysisBase.Convex.orderReversingInvolution_deltaFn_affine_rep {n : ℕ} (hn : 1 ≤ n)
  {T : (EuclideanSpace ℝ (Fin n) → EReal) → EuclideanSpace ℝ (Fin n) → EReal}
  (hT : AnalysisBase.Convex.IsOrderReversingInvolution T) :
  ∃ c₀ c₁ B v₀ v₁,
    0 < c₁ ∧
      IsUnit B.det ∧
        ∀ (z : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)),
          T (AnalysisBase.Convex.deltaFn z c) x =
            ↑(inner ℝ (AnalysisBase.Convex.matMulVec B z + v₁) x + inner ℝ v₀ z - c₁ * c + c₀)
```

**Proof record:** [[Legendre-Characterization-Delta-Representation.proof]]

## Lean dependencies

- [[Delta-And-Affine-Functions]]
- [[Euclidean-Legendre-Transform]]
- [[Order-Reversing-Involution]]
<!-- generated:end -->
