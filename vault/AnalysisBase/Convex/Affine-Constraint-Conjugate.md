---
type: "theorem"
title: "Conjugate of an affine constraint"
summary: "An affine cost on a translated subspace has a finite conjugate precisely on the corresponding annihilator."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.affine_constraint_conjugate"]
challenge: "Challenges.AnalysisBase.Convex.AffineConstraint"
task: "AFFINE-CONSTRAINT-CONJUGATE"
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $E$ be a real normed space, $S\subseteq E$ a linear subspace, $x_0\in E$, and
$\ell,p\in E^*$ continuous real linear functionals. For $c\in\mathbb R$, define
$$
f(x)=\begin{cases}\ell(x)+c,&x-x_0\in S,\\+\infty,&x-x_0\notin S.\end{cases}
$$
Its [[Fenchel-Conjugate|Fenchel conjugate]] satisfies
$$
f^*(p)=\begin{cases}
(p-\ell)(x_0)-c,&p(v)=\ell(v)\text{ for every }v\in S,\\
+\infty,&\text{otherwise}.
\end{cases}
$$
No closedness assumption on $S$ is required.

## Why it matters

This identifies the finite dual domain for a continuous affine cost subject to an affine
constraint. It is the abstract calculation underlying the terminal constraint in the
Gomes–Ricciardi variational formulation.

## Proof idea

If $p-\ell$ annihilates $S$, the expression defining the supremum is constant on $x_0+S$;
elsewhere it is $-\infty$. The point $x_0$ gives equality. If annihilation fails, scaling a
vector in $S$ produces values above every real number, so the supremum is $+\infty$.

## Fidelity

The statement is exactly G1 of `GR_VARIATIONAL_PLAN.md`, with its namespace changed to
`AnalysisBase.Convex` and every binder retained. Brezis, §1.4, Example 2, printed p. 14,
gives the subspace-annihilator formula. Ekeland–Temam, I §4, printed p. 17, formulas (4.5)
and (4.7)–(4.9), supplies translation and affine perturbation. These references are recorded
in the delegated plan as B2 and B1; this theorem combines them.

Paper correspondence: Gomes–Ricciardi (2026), `final_version.tex`, lines 1211–1254.
The paper's identification of the annihilator with a weak PDE constraint is not asserted:
the plan flags a separate density and test-space issue at lines 1222–1233. Here the subspace
and continuous affine functional are explicit, and the cost takes extended-real values.
No totalized integral is used. No new bibliography key or definition is introduced.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.AffineConstraint`

**Lean:** `AnalysisBase.Convex.affine_constraint_conjugate`, in `AnalysisBase.Convex.AffineConstraint`

```lean
AnalysisBase.Convex.affine_constraint_conjugate.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (S : Submodule ℝ E) (x₀ : E) (ℓ p : StrongDual ℝ E) (c : ℝ) :
  AnalysisBase.Convex.conjugate (fun x => if x - x₀ ∈ S then ↑(ℓ x + c) else ⊤) p =
    if ∀ v ∈ S, p v = ℓ v then ↑((p - ℓ) x₀ - c) else ⊤
```

**Proof record:** [[Affine-Constraint-Conjugate.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
<!-- generated:end -->
