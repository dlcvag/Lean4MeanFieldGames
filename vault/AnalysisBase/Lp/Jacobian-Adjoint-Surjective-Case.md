---
type: "theorem"
title: "Jacobian determinant identity for right-coisometric polar factorizations"
summary: "If L = S O* on finite-dimensional real inner product spaces with O* O = I and S symmetric, then (det S)^2 equals det(L L*)."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.abs_det_sq_eq_det_comp_adjoint"]
challenge: "Challenges.AnalysisBase.Lp.JacobianAdjoint"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ and $F$ be finite-dimensional real inner product spaces, let $L : E \to F$, $O : F \to E$, and $S : F \to F$ be $\mathbb{R}$-linear maps, and write $T^*$ for the Hilbert-space adjoint of a linear map $T$. If $O^* \circ O = \operatorname{id}_F$, $S$ is symmetric ($\langle S x, y \rangle = \langle x, S y \rangle$ for all $x, y \in F$), and $L = S \circ O^*$, then
$$|\det S|^2 = \det(L \circ L^*).$$

## Why it matters

In the coarea formula for maps from $\mathbb{R}^n$ to $\mathbb{R}^m$ ($n \ge m$), the coarea Jacobian of a linear map $L$ is defined via $L = S \circ O^*$ as $|\det S|$ and evaluated as $\sqrt{\det(L \circ L^*)}$; this algebraic identity connects the two and shows independence of the choice of $O$ and $S$.

## Proof idea

Taking adjoints in $L = S \circ O^*$ using $S^* = S$ and $O^{**} = O$ gives $L^* = O \circ S$, reducing the claim to [[Jacobian-Adjoint-Injective-Case]] applied to $L^* : F \to E$, since $(L^*)^* \circ L^* = L \circ L^*$.

## Fidelity

Evans and Gariepy (2015), Section 3.2.1, Theorem 3.6(ii), printed p. 111. As in [[Jacobian-Adjoint-Injective-Case]], the book defines the Jacobian $\llbracket L \rrbracket = |\det S|$ (Definition 3.4, printed p. 111) using the polar decomposition $L = S \circ O^*$ for $n \ge m$ from Theorem 3.5 (printed pp. 109--110), which is not formalized here; the Lean statement instead quantifies over any factorization $L = S \circ O^*$ with $O^* \circ O = \operatorname{id}_F$ and symmetric $S$ between arbitrary finite-dimensional real inner product spaces $E$ and $F$ (where $O^* \circ O = \operatorname{id}_F$ implies $\dim F \le \dim E$).

## References

- [@evansgariepy2015, Theorem 3.6(ii), p. 111] generalized: the book takes $L : \mathbb{R}^n \to \mathbb{R}^m$ with $n \ge m$ and writes $L = S \circ O^*$ as in its polar decomposition theorem, with $\llbracket L \rrbracket = |\det S|$; ours is stated for arbitrary finite-dimensional real inner product spaces $E, F$ and any factorization with $O^* \circ O = \mathrm{id}_F$ and $S$ symmetric, with no polar decomposition, and the conclusion is written $|\det S|^2 = \det(L \circ L^*)$ instead of with the Jacobian symbol. Anchor: "Jacobians and adjoints".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.JacobianAdjoint`

**Lean:** `AnalysisBase.Lp.abs_det_sq_eq_det_comp_adjoint`, in `AnalysisBase.Lp.JacobianAdjoint`

```lean
AnalysisBase.Lp.abs_det_sq_eq_det_comp_adjoint.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F) (O : F →ₗ[ℝ] E) (S : F →ₗ[ℝ] F)
  (hO : LinearMap.adjoint O ∘ₗ O = LinearMap.id) (hS : S.IsSymmetric)
  (hL : L = S ∘ₗ LinearMap.adjoint O) :
  |LinearMap.det S| ^ 2 = LinearMap.det (L ∘ₗ LinearMap.adjoint L)
```

**Proof record:** [[Jacobian-Adjoint-Surjective-Case.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
