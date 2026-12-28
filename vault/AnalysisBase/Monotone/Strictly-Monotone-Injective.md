---
type: "theorem"
title: "Strict monotonicity implies injectivity"
summary: "Positive dual pairing of operator differences at distinct points guarantees injectivity."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.strictly_monotone_injective"]
challenge: "Challenges.AnalysisBase.Monotone.BrowderMinty"
sources: ["evansPartialDifferentialEquations2010", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its continuous dual, and let $A : X\to X'$. Assume that $A$ is strictly monotone, meaning that
$$
\langle Au-Av,u-v\rangle>0
\qquad\text{for all }u,v\in X\text{ with }u\ne v,
$$
where $\langle f,x\rangle=f(x)$. Then $A$ is injective: for all $u,v\in X$, the equality $Au=Av$ implies $u=v$.

## Why it matters

Any equation $Au=f$ has at most one solution under strict monotonicity. Combined with [[Browder-Minty-Surjective]], this gives uniqueness as well as existence for operators satisfying both sets of hypotheses.

## Proof idea

If $Au=Av$ and $u\ne v$, strict monotonicity makes $\langle Au-Av,u-v\rangle$ positive, while $Au-Av=0$ makes it zero. This contradiction proves injectivity.

## Fidelity

Evans (2010), Section 9.1, Theorem 4, printed p. 533, proves uniqueness of the weak solution of a nonlinear Dirichlet problem under condition (20), printed p. 532. Although Evans calls this strict monotonicity, that condition gives a uniform positive quadratic lower bound on coefficient differences. Lean isolates the abstract uniqueness argument on a real normed space and assumes only positivity of the dual pairing at distinct points. It does not include the PDE domain, coefficients, boundary conditions or weak-solution formulation.

Brezis (2011), Section 5.3, Remark 8(a), printed p. 140, gives injectivity for the bounded linear operator representing a continuous coercive bilinear form on a real Hilbert space. Lean uses the same contradiction between equality of images and positivity, but allows nonlinear maps into the continuous dual of any real normed space and assumes only the strict inequality displayed above. It assumes no reflexivity, completeness, continuity or coercivity and asserts no existence. Strict monotonicity is written directly as a hypothesis, with no new project definition.

Neither source prints this abstract statement: it is a project lemma, approved on the auditors' proof sketches.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.BrowderMinty`

**Lean:** `AnalysisBase.Monotone.strictly_monotone_injective`, in `AnalysisBase.Monotone.BrowderMinty`

```lean
AnalysisBase.Monotone.strictly_monotone_injective.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {A : X → StrongDual ℝ X}
  (hstrict : ∀ (u v : X), u ≠ v → 0 < (A u - A v) (u - v)) : Function.Injective A
```

**Proof record:** [[Strictly-Monotone-Injective.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
