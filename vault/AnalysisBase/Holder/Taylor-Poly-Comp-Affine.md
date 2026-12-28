---
type: "theorem"
title: "Taylor polynomials and change of variables"
summary: "The Taylor polynomial of u composed with an affine isomorphism z ↦ b + L z is the Taylor polynomial of u at the image point, composed with the isomorphism; in particular rescaling x ↦ x₀ + ρ y with ρ ≠ 0 commutes with taking Taylor polynomials."
tags: ["analysis", "holder-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Holder.taylorPoly_comp_affine", "AnalysisBase.Holder.taylorPoly_comp_smul"]
challenge: "Challenges.AnalysisBase.Holder.TaylorJets"
sources: []
authored_by: ["claude"]
---

## Statement

Let $E$, $F$ and $G$ be real normed spaces, $u : E \to F$ and $k \in \mathbb{N}$. Write $T_k$ for the Taylor polynomial of [[Taylor-Poly]].

1. Let $L : G \to E$ be a linear homeomorphism (a continuous linear bijection with continuous inverse) and $b \in E$. For $A(z) = b + L z$ and all $z_0, z \in G$,
$$T_k (u \circ A)(z_0; z) = T_k u(A z_0; A z).$$
2. Let $\rho \ne 0$ be real and $x_0 \in E$, and put $v(y) = u(x_0 + \rho y)$. Then for all $y \in E$,
$$T_k v(0; y) = T_k u(x_0; x_0 + \rho y).$$

## Why it matters

It is used for blow-up and rescaling arguments, where one passes from a ball of radius $r$ to the unit ball and wants the Taylor polynomial to follow.

## Proof idea

The chain rule for iterated derivatives under composition with a continuous linear equivalence gives $D^j(u \circ A)(z_0)[h]^j = D^j u(A z_0)[L h]^j$, and $A z - A z_0 = L(z - z_0)$. Part 2 is the case $G = E$, $L = \rho \cdot \mathrm{id}$, $b = x_0$, with $z_0 = 0$.

## Fidelity

This is the invariance of Taylor polynomials under affine changes of variables. Invertibility of $L$ is needed for the chain rule for iterated derivatives; part 2 assumes $\rho \ne 0$ for that reason. For $\rho = 0$ the equality of part 2 still holds, trivially, since both sides are $u(x_0)$, but the Lean statement doesn't cover it. No smoothness of $u$ is assumed, and none is needed since both sides use the same derivative values, junk or not: the equality is exact. Project lemma: it has no printed source in this form.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Holder.TaylorJets`

**Lean:** `AnalysisBase.Holder.taylorPoly_comp_affine`, in `AnalysisBase.Holder.TaylorJets`

```lean
AnalysisBase.Holder.taylorPoly_comp_affine.{u_1, u_2, u_3} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type u_3}
  [NormedAddCommGroup G] [NormedSpace ℝ G] (L : G ≃L[ℝ] E) (b : E) (k : ℕ) (u : E → F) (z₀ z : G) :
  AnalysisBase.Holder.taylorPoly k (fun y => u (b + L y)) z₀ z =
    AnalysisBase.Holder.taylorPoly k u (b + L z₀) (b + L z)
```

**Proof record:** [[Taylor-Poly-Comp-Affine.proof]]

## Lean dependencies

- [[Taylor-Poly]]
<!-- generated:end -->
