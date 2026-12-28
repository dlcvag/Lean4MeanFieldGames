---
type: "theorem"
title: "Jacobian determinant identity for left-isometric polar factorizations"
summary: "If L = O S on finite-dimensional real inner product spaces with O* O = I and S symmetric, then (det S)^2 equals det(L* L)."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.abs_det_sq_eq_det_adjoint_comp"]
challenge: "Challenges.AnalysisBase.Lp.JacobianAdjoint"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ and $F$ be finite-dimensional real inner product spaces, let $L, O : E \to F$ be $\mathbb{R}$-linear maps, and let $S : E \to E$ be an $\mathbb{R}$-linear map. Write $T^*$ for the Hilbert-space adjoint of a linear map $T$. If $O^* \circ O = \operatorname{id}_E$, $S$ is symmetric ($\langle S x, y \rangle = \langle x, S y \rangle$ for all $x, y \in E$), and $L = O \circ S$, then
$$|\det S|^2 = \det(L^* \circ L).$$

## Why it matters

In the area formula for maps from $\mathbb{R}^n$ into $\mathbb{R}^m$ ($n \le m$), the $n$-dimensional Jacobian of a linear map $L$ is defined from its polar factorization $L = O \circ S$ as $|\det S|$ while computed in coordinates as $\sqrt{\det(L^* \circ L)}$; this identity both equates the two expressions and shows $|\det S|$ does not depend on the choice of $(O, S)$.

## Proof idea

Taking adjoints in $L = O \circ S$ and using $S^* = S$ gives $L^* = S \circ O^*$. Composing with $L$ and applying $O^* \circ O = \operatorname{id}_E$ yields $L^* \circ L = S \circ (O^* \circ O) \circ S = S \circ S$, so $\det(L^* \circ L) = (\det S)^2 = |\det S|^2$.

## Fidelity

Evans and Gariepy (2015), Section 3.2.1, Theorem 3.6(i), printed p. 111. The book works on $E = \mathbb{R}^n$ and $F = \mathbb{R}^m$ with $n \le m$, defines the Jacobian $\llbracket L \rrbracket = |\det S|$ (Definition 3.4, printed p. 111) via the polar decomposition $L = O \circ S$ whose existence is Theorem 3.5 (printed pp. 109--110 in the revised 2015 edition), and writes $\llbracket L \rrbracket^2 = \det(L^* \circ L)$. Because polar decomposition and $\llbracket L \rrbracket$ are not introduced here, the Lean declaration takes $L, O, S$ with $O^* \circ O = \operatorname{id}_E$, $S$ symmetric, and $L = O \circ S$ as hypotheses on arbitrary finite-dimensional real inner product spaces $E$ and $F$ (note that $O^* \circ O = \operatorname{id}_E$ makes $O$ injective, forcing $\dim E \le \dim F$ automatically).

## References

- [@evansgariepy2015, Theorem 3.6(i), p. 111] generalized: ours is on arbitrary finite-dimensional real inner product spaces `E`, `F`, taking `L = O ∘ S` with `O* ∘ O = id` and `S` symmetric as hypotheses, and the conclusion `|det S|^2 = det(L* ∘ L)`; the book works in `R^n`, `R^m` with `n <= m`, where `[[L]] = |det S|` is defined by the polar decomposition (Definition 3.4). Anchor: "Jacobians and adjoints".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.JacobianAdjoint`

**Lean:** `AnalysisBase.Lp.abs_det_sq_eq_det_adjoint_comp`, in `AnalysisBase.Lp.JacobianAdjoint`

```lean
AnalysisBase.Lp.abs_det_sq_eq_det_adjoint_comp.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (L O : E →ₗ[ℝ] F) (S : E →ₗ[ℝ] E)
  (hO : LinearMap.adjoint O ∘ₗ O = LinearMap.id) (hS : S.IsSymmetric) (hL : L = O ∘ₗ S) :
  |LinearMap.det S| ^ 2 = LinearMap.det (LinearMap.adjoint L ∘ₗ L)
```

**Proof record:** [[Jacobian-Adjoint-Injective-Case.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
