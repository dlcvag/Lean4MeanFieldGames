---
type: "theorem"
title: "Fréchet derivative of a strictly convex function is strictly monotone"
summary: "If a real-valued function on a normed space is strictly convex on a set $s$, then its Fréchet derivatives at distinct points $p, q \\in s$ satisfy $(f_p - f_q)(p - q) > 0$."
tags: ["analysis", "convexity", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.fderiv_strictMono_of_strictConvexOn"]
challenge: "Challenges.AnalysisBase.Convex.StrictMonotoneGradient"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real normed vector space, let $s \subseteq E$, and let $f : E \to \mathbb{R}$ be strictly convex on $s$. If $p, q \in s$ with $p \neq q$, and $f$ has Fréchet derivatives $f_p, f_q \in E^*$ at $p$ and $q$ respectively, then
$$
(f_p - f_q)(p - q) > 0.
$$

## Why it matters

Strict monotonicity of the derivative of a strictly convex Hamiltonian or coupling yields uniqueness of solutions in monotone mean-field game systems and variational inequalities.

## Proof idea

Restrict $f$ to the line segment $\gamma(t) = q + t(p - q)$ for $t \in [0, 1]$, obtaining a strictly convex scalar function $g = f \circ \gamma$ with $g'(0) = f_q(p - q)$ and $g'(1) = f_p(p - q)$. Strict convexity on $[0, 1]$ gives $g'(0) < g(1) - g(0) < g'(1)$, hence $(f_p - f_q)(p - q) > 0$.

## Fidelity

No source prints this statement; it is a project lemma. Ekeland and Témam (1999), Chapter I, §5.2, print the tangent characterization of strict convexity in Proposition I.5.4 (equivalence (5.14) $\Leftrightarrow$ (5.15), printed p. 25) and monotonicity of the derivative of a convex function in Proposition I.5.5 (eq. (5.20), printed pp. 25–26), but not strict monotonicity. The statement follows from (5.15): applying it to $(p,q)$ and to $(q,p)$ and adding the two strict inequalities gives $(f_p-f_q)(p-q)>0$.

The source works with a Gâteaux differential $F'(u)\in V^*$ on a real locally convex space $V$ (Definition I.5.2, printed p. 23). This note assumes the stronger hypothesis that $f$ has Fréchet derivatives at $p$ and $q$ on a real normed space; a Fréchet derivative is a Gâteaux derivative, so the hypothesis is stronger than the source's, and the note makes no claim for a function that is only Gâteaux differentiable. The Lean statement uses explicit `HasFDerivAt` witnesses `fp`, `fq` rather than totalized `fderiv`.

Vacuity check: `HasFDerivAt` witnesses ensure genuine Fréchet differentiability at $p$ and $q$; any strictly convex smooth function (such as $x \mapsto \Vert x \Vert^2$ on a Hilbert space) satisfies all hypotheses.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.StrictMonotoneGradient`

**Lean:** `AnalysisBase.Convex.fderiv_strictMono_of_strictConvexOn`, in `AnalysisBase.Convex.StrictMonotoneGradient`

```lean
AnalysisBase.Convex.fderiv_strictMono_of_strictConvexOn.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {s : Set E} {f : E → ℝ} (hf : StrictConvexOn ℝ s f) {p q : E} (hp : p ∈ s)
  (hq : q ∈ s) (hpq : p ≠ q) {fp fq : E →L[ℝ] ℝ} (hfp : HasFDerivAt f fp p)
  (hfq : HasFDerivAt f fq q) : 0 < (fp - fq) (p - q)
```

**Proof record:** [[Fderiv-StrictMono-Of-StrictConvexOn.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
