---
type: "theorem"
title: "Characterization of the Legendre transform (Artstein-Avidan and Milman)"
summary: "For n >= 1, every order-reversing involution of Cvx(R^n) is a Legendre transform up to a symmetric invertible linear change of variables and affine terms: T phi (x) = phi*(Bx + v0) + v0.x + c0."
tags: ["analysis", "convexity", "legendre-transform"]
aliases: []
lean: ["AnalysisBase.Convex.orderReversingInvolution_eq_legendre_transform"]
challenge: "Challenges.AnalysisBase.Convex.LegendreCharacterization"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---
## Statement

Let $n \ge 1$ and let $T$ be an [[Order-Reversing-Involution]] of $\mathrm{Cvx}(\mathbb{R}^n)$ ([[Legendre-Characterization-Class]]). Then there are $c_0 \in \mathbb{R}$, $v_0 \in \mathbb{R}^n$ and an invertible symmetric real $n \times n$ matrix $B$ such that, for every $\phi \in \mathrm{Cvx}(\mathbb{R}^n)$ and every $x \in \mathbb{R}^n$,
$$
(T\phi)(x) = \phi^*(Bx + v_0) + v_0 \cdot x + c_0,
$$
where $\phi^*$ is the [[Euclidean-Legendre-Transform]].

## Why it matters

It shows that the Legendre transform is, up to the obvious symmetries, the only order-reversing involution of the lower semicontinuous convex functions: duality in convex analysis is forced by these two properties alone. In Tran's book it explains why the Legendre transform links the Lagrangian and the Hamiltonian.

## Proof idea

By [[Legendre-Characterization-Delta-Representation]], $T(D_z + c)(x) = (Bz + v_1) \cdot x + v_0 \cdot z - c_1 c + c_0$ with $c_1 > 0$ and $B$ invertible. Then [[Legendre-Characterization-Normalization]] gives $B$ symmetric, $c_1 = 1$, $v_0 = v_1$, and the stated formula on the whole class.

## Fidelity

Tran (2021), Theorem C.1, `appendix-L-characterization.tex`, lines 37–47 (label `thm: char of Legendre transform`), after Artstein-Avidan and Milman.

Differences:

- The class is the corrected one of [[Legendre-Characterization-Class]]: misprint 34 in `paper_registry/misprints/Tran2021.md`, finding `TRAN-APP-C-CVX-CLASS`.
- The hypothesis $n \ge 1$ is explicit. For $n = 0$ the theorem is false: $\mathrm{Cvx}(\mathbb{R}^0)$ is in bijection with $[-\infty, +\infty]$, where the stated form reads $T(r) = c_0 - r$; but $T(r) = -r/2$ for $r \ge 0$, $T(r) = -2r$ for $r < 0$, extended by $T(\pm\infty) = \mp\infty$, is an order-reversing involution not of that form (the module docstring of `AnalysisBase.Convex.LegendreCharacterizationLemmas` records this).
- $T$ is a map on all functions $\mathbb{R}^n \to [-\infty, +\infty]$, and only its values on the class matter, as in the book's $T : \mathrm{Cvx}(\mathbb{R}^n) \to \mathrm{Cvx}(\mathbb{R}^n)$.

Vacuity check: the hypotheses are satisfiable (the Legendre transform, with $B = I$, $v_0 = 0$, $c_0 = 0$). The conclusion's $\phi^*$ is a supremum in $[-\infty, +\infty]$, always defined; no derivative, integral or division appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.LegendreCharacterization`

**Lean:** `AnalysisBase.Convex.orderReversingInvolution_eq_legendre_transform`, in `AnalysisBase.Convex.LegendreCharacterization`

```lean
AnalysisBase.Convex.orderReversingInvolution_eq_legendre_transform {n : ℕ} (hn : 1 ≤ n)
  {T : (EuclideanSpace ℝ (Fin n) → EReal) → EuclideanSpace ℝ (Fin n) → EReal}
  (hT : AnalysisBase.Convex.IsOrderReversingInvolution T) :
  ∃ c₀ v₀ B,
    IsUnit B.det ∧
      B.transpose = B ∧
        ∀ {φ : EuclideanSpace ℝ (Fin n) → EReal},
          φ ∈ AnalysisBase.Convex.CvxClass n →
            ∀ (x : EuclideanSpace ℝ (Fin n)),
              T φ x =
                AnalysisBase.Convex.euclideanLegendre φ (AnalysisBase.Convex.matMulVec B x + v₀) +
                  ↑(inner ℝ v₀ x + c₀)
```

**Proof record:** [[Legendre-Transform-Characterization.proof]]

## Lean dependencies

- [[Euclidean-Legendre-Transform]]
- [[Legendre-Characterization-Class]]
- [[Order-Reversing-Involution]]
<!-- generated:end -->
