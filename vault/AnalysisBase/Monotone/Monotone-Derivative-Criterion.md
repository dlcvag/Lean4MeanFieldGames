---
type: "theorem"
title: "Derivative criterion for monotone operators"
summary: "A differentiable operator on an open convex set is monotone iff the quadratic form of its derivative is nonnegative."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.isMonotoneOperator_iff_fderiv_nonneg", "AnalysisBase.Monotone.strongMonotone_iff_fderiv_le", "AnalysisBase.Monotone.strongMonotone_iff_pairing_deriv", "AnalysisBase.Monotone.inner_sub_nonneg_iff_inner_fderiv_nonneg", "AnalysisBase.Monotone.strongMonotone_inner_iff_inner_fderiv_le"]
challenge: "Challenges.AnalysisBase.Monotone.DerivativeCriterion"
task: "MONOTONE-DERIVATIVE-CRITERION"
sources: []
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, $S\subseteq X$ open and convex, and $A:X\to X^*$ with Fréchet derivative $A'(x):X\to X^*$ at every $x\in S$. Then $A$ is a [[Monotone-Operator|monotone operator]] on $S$ if and only if $\langle A'(x)\xi,\xi\rangle\ge0$ for all $x\in S$ and $\xi\in X$. More generally, for $c\in\mathbb R$, $c\|x-y\|^2\le\langle A(x)-A(y),x-y\rangle$ on $S$ iff $c\|\xi\|^2\le\langle A'(x)\xi,\xi\rangle$ on $S$.

For a real inner product space $E$ and $F:E\to E$ with derivative $DF(x)$ on $S$: $\langle F(x)-F(y),x-y\rangle\ge c\|x-y\|^2$ on $S$ iff $\langle DF(x)\xi,\xi\rangle\ge c\|\xi\|^2$ on $S$; in finite dimension the second condition for $c=0$ says that the symmetric part of the Jacobian is positive semidefinite. An abstract form for a pairing $P(x,w)$, linear in $w$, with derivative $Q$ along lines is also stated.

## Why it matters

It reduces the monotonicity of a map, such as the Lasry-Lions map of a Hamiltonian, to a pointwise matrix inequality, see [[Lasry-Lions-Pairing-Iff-Matrix]].

## Proof idea

Forward: for $x\in S$, $\xi\in X$ and small $t>0$ the hypothesis at $(x+t\xi,x)$ gives $t\langle A(x+t\xi)-A(x),\xi\rangle\ge ct^2\|\xi\|^2$, so the difference quotient of $t\mapsto\langle A(x+t\xi),\xi\rangle$ at $0$ is at least $c\|\xi\|^2$, and its limit is $\langle A'(x)\xi,\xi\rangle$. Converse: for $x,y\in S$ and $w=x-y$ the function $\varphi(t)=\langle A(y+tw),w\rangle-ct\|w\|^2$ has derivative $\langle A'(y+tw)w,w\rangle-c\|w\|^2\ge0$ on $[0,1]$ (convexity keeps the segment in $S$), so $\varphi(1)\ge\varphi(0)$.

## Fidelity

`IsMonotoneOperator S A` is exactly the nonnegativity of $\langle A(x)-A(y),x-y\rangle$ on $S$, so the case $c=0$ is the stated form. Openness of $S$ is used for the forward direction and convexity for the converse; both are necessary in general. Differentiability is assumed at every point of $S$, so no `fderiv` junk value enters. A project lemma, generalized from the instance in a paper formalization to Banach-space operators and inner product spaces.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.DerivativeCriterion`

**Lean:** `AnalysisBase.Monotone.isMonotoneOperator_iff_fderiv_nonneg`, in `AnalysisBase.Monotone.DerivativeCriterion`

```lean
AnalysisBase.Monotone.isMonotoneOperator_iff_fderiv_nonneg.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X} (hSo : IsOpen S) (hSc : Convex ℝ S)
  {A : X → StrongDual ℝ X} {A' : X → X →L[ℝ] StrongDual ℝ X}
  (hA : ∀ x ∈ S, HasFDerivAt A (A' x) x) :
  AnalysisBase.Monotone.IsMonotoneOperator S A ↔ ∀ x ∈ S, ∀ (ξ : X), 0 ≤ ((A' x) ξ) ξ
```

**Proof record:** [[Monotone-Derivative-Criterion.proof]]

## Lean dependencies

- [[Monotone-Operator]]
<!-- generated:end -->
