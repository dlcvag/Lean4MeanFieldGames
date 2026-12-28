---
type: "theorem"
title: "Browder–Minty surjectivity theorem"
summary: "A monotone, hemicontinuous, coercive operator on a reflexive real normed space maps onto its continuous dual."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.browder_minty_surjective"]
challenge: "Challenges.AnalysisBase.Monotone.BrowderMinty"
sources: ["brezisFunctionalAnalysisSobolev2010", "evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its continuous dual, and assume that the canonical map $J : X \to X''$, defined by $(Jx)(f) = f(x)$, is surjective. Let $A : X \to X'$ be [[Monotone-Operator|monotone]], [[Hemicontinuous-Operator|hemicontinuous]] and [[Coercive-Operator|coercive]] on all of $X$. Explicitly, assume that
$$
\langle Au-Av,u-v\rangle \ge 0 \qquad (u,v\in X),
$$
that $t \mapsto \langle A((1-t)u+tv),w\rangle$ is continuous on $[0,1]$ for every $u,v,w\in X$, and that there exists $v_0\in X$ such that
$$
\frac{\langle Av-Av_0,v-v_0\rangle}{\|v\|}\longrightarrow +\infty
\qquad\text{as }\|v\|\longrightarrow\infty.
$$
Here $\langle f,x\rangle=f(x)$ is the dual pairing. Then $A$ is surjective: for every $f\in X'$ there exists $u\in X$ with $Au=f$.

## Why it matters

This turns the existence theory for monotone variational inequalities into solvability of nonlinear equations with arbitrary data in the dual space. Together with [[Strictly-Monotone-Injective]], it gives unique solvability when strict monotonicity is also available.

## Proof idea

For fixed $f\in X'$, set $Bv=Av-f$. Subtracting a fixed functional preserves monotonicity, hemicontinuity and the shifted coercivity condition. Apply [[Strong-VI-Reflexive]] to $B$ on $X$ to obtain $u$ with $\langle Au-f,v-u\rangle\ge0$ for every $v\in X$. Testing with $v=u+w$ and $v=u-w$ shows that $\langle Au-f,w\rangle=0$ for every $w\in X$, hence $Au=f$.

## Fidelity

Brezis (2011), Problem 31, Part B, Question 3, printed p. 484, states Minty–Browder surjectivity in the reflexive Banach-space setting introduced on printed p. 483. It assumes norm continuity and coercivity in the form $\langle Av,v\rangle/\|v\|\to+\infty$. Lean assumes continuity only of scalar pairings along segments and uses the shifted coercivity formula displayed in the Statement. These are the project's existing specification definitions; the two coercivity formulas are not identified here. Reflexivity is expressed as surjectivity of the canonical map into the continuous bidual. There is no separate completeness hypothesis in the Lean signature. The dual is Mathlib's `StrongDual ℝ X`, and no linearity of $A$ is assumed.

Evans (2010), Section 9.1, Theorem 3, printed pp. 531–532, proves existence of a weak solution to a particular nonlinear Dirichlet problem. It is a PDE application of the monotone-operator method, rather than this abstract surjectivity statement: the Lean theorem has no spatial domain, coefficients, boundary condition or Sobolev-space assumptions.

Coercivity is a limit along the cobounded filter on $X$. Division by $\|v\|$ at $v=0$ does not affect the limit at infinity. On the zero space the filter is empty, but the surjectivity conclusion is still valid. This theorem asserts existence, without uniqueness or an inverse estimate.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.BrowderMinty`

**Lean:** `AnalysisBase.Monotone.browder_minty_surjective`, in `AnalysisBase.Monotone.BrowderMinty`

```lean
AnalysisBase.Monotone.browder_minty_surjective.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] (hX : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ X))
  {A : X → StrongDual ℝ X} (hmono : AnalysisBase.Monotone.IsMonotoneOperator Set.univ A)
  (hhemi : AnalysisBase.Monotone.IsHemicontinuousOperator Set.univ A)
  (hcoer : AnalysisBase.Monotone.IsCoerciveOperator Set.univ A) : Function.Surjective A
```

**Proof record:** [[Browder-Minty-Surjective.proof]]

## Lean dependencies

- [[Coercive-Operator]]
- [[Hemicontinuous-Operator]]
- [[Monotone-Operator]]
<!-- generated:end -->
