---
type: "theorem"
title: "Properness, closedness, and convexity of an affine constraint"
summary: "A continuous affine cost restricted to a nonempty closed affine subspace is proper, lower semicontinuous, and convex."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.affine_constraint_proper_closed_convex"]
challenge: "Challenges.AnalysisBase.Convex.AffineConstraint"
task: "AFFINE-CONSTRAINT-PROPER-CLOSED-CONVEX"
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $E$ be a real normed space, $S\subseteq E$ a closed linear subspace, $x_0\in E$,
$\ell\in E^*$ a continuous real linear functional, and $c\in\mathbb R$. Define
$$
f(x)=\begin{cases}\ell(x)+c,&x-x_0\in S,\\+\infty,&x-x_0\notin S.\end{cases}
$$
Then $f$ is [[Proper-Function|proper]] and lower semicontinuous on $E$, and its real values
are convex on its finite domain $\{x:f(x)<+\infty\}=x_0+S$. Thus $f$ never takes
$-\infty$, is finite somewhere, has closed sublevel sets, and satisfies the convexity
inequality whenever both endpoints lie in its finite domain.

## Why it matters

This supplies the proper closed convex constraint functional used in variational duality.
Together with [[Affine-Constraint-Conjugate]], it gives both the regularity and the exact
dual domain of an affine constraint.

## Proof idea

The point $x_0$ proves nonempty finite domain. A finite sublevel set is the intersection
of the closed affine subspace with a closed sublevel set of the continuous affine cost.
The translated subspace is convex, and a real affine function is convex there.

## Fidelity

The statement is exactly G1 of `GR_VARIATIONAL_PLAN.md`, with its namespace changed to
`AnalysisBase.Convex` and every binder retained. The plan's B2 is Brezis, §1.4, Example 2,
printed p. 14; the properness and closed-convex assertions here additionally use elementary
affine continuity. Ekeland–Temam, I §4, printed p. 17, gives the surrounding affine
perturbation calculus (plan B1). This is an elementary consequence, not a separately
numbered theorem in either cited book.

Paper correspondence: Gomes–Ricciardi (2026), `final_version.tex`, lines 1132–1146.
The functional is extended-real-valued, and continuity of $\ell$ is an explicit hypothesis.
This follows the plan's warning at paper lines 607, 935, and 1184: integrability and
boundedness of a concrete boundary functional must be proved before instantiating it.
The theorem does not identify a PDE test space or assert a density bridge. Convexity is
stated on the finite domain using real values, matching the existing specification.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.AffineConstraint`

**Lean:** `AnalysisBase.Convex.affine_constraint_proper_closed_convex`, in `AnalysisBase.Convex.AffineConstraint`

```lean
AnalysisBase.Convex.affine_constraint_proper_closed_convex.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Submodule ℝ E) (hS : IsClosed ↑S) (x₀ : E)
  (ℓ : StrongDual ℝ E) (c : ℝ) :
  have f := fun x => if x - x₀ ∈ S then ↑(ℓ x + c) else ⊤;
  AnalysisBase.Convex.IsProper f ∧
    LowerSemicontinuous f ∧ ConvexOn ℝ {x | f x < ⊤} fun x => (f x).toReal
```

**Proof record:** [[Affine-Constraint-Proper-Closed-Convex.proof]]

## Lean dependencies

- [[Proper-Function]]
<!-- generated:end -->
