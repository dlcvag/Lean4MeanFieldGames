---
type: "theorem"
title: "Integration by parts on a box with zero boundary values"
summary: "If one smooth factor vanishes on the topological boundary of a closed box, integration by parts has no boundary term."
tags: ["analysis", "domains", "integration-by-parts"]
aliases: []
lean: ["AnalysisBase.Domains.box_integration_by_parts_zero_boundary"]
challenge: "Challenges.AnalysisBase.Domains.BoxIntegrationByParts"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $n$ be a nonnegative integer and let $a,b\in\mathbb R^{n+1}$ satisfy $a_j\le b_j$ for
every coordinate $j$, allowing equal endpoints. Set $B=\prod_{j=1}^{n+1}[a_j,b_j]$. Let
$u,v:\mathbb R^{n+1}\to\mathbb R$ be of class $C^1$ on an open neighborhood of $B$.
Suppose that $u(x)=0$ for every $x$ in the topological boundary $\partial B$ of $B$ in
$\mathbb R^{n+1}$. Then, for every $i\in\{1,\ldots,n+1\}$,
$$
\int_B u(x)\,\partial_i v(x)\,dx
=-\int_B v(x)\,\partial_i u(x)\,dx,
$$
where $e_i$ is the $i$-th coordinate vector, $\partial_iw(x)=Dw(x)e_i$, and both integrals use
Lebesgue measure. The boundary condition is pointwise and is imposed only on $u$. In particular,
$n=0$ gives the one-dimensional case; if any side is collapsed, $\partial B=B$.

## Why it matters

The identity removes boundary terms when a smooth test factor has zero boundary values. It is
a classical starting point for weak derivatives and homogeneous Dirichlet formulations on
rectangular domains.

## Proof idea

Use [[Box-Integration-By-Parts]]. Each upper and lower face lies in the topological boundary
of the closed box, including when a side is collapsed. Thus $u$ vanishes at every point of
each face, both face product integrands are zero, and the boundary contribution disappears.

## Fidelity

This is the zero-boundary corollary of Evans, *Partial Differential Equations*, second edition
(2010), Appendix C.2, Theorem 2, equation (3), printed p. 712. The corollary is not separately
numbered there. Evans's section assumes a bounded open set with $C^1$ boundary (printed
p. 711); Lean proves the box analogue through explicit face integrals. Boxes with corners
are not smooth domains, so this is not a literal specialization of his domain hypothesis.
Interchanging $u$ and $v$ in his formula puts the derivative on $v$ on the left as in Lean.

Evans defines $C^1(\overline U)$ using continuous extensions of interior derivatives to the
closure (Appendix A, printed p. 702). Lean instead takes functions on the whole ambient space
that satisfy `ContDiffAt ℝ 1` at every point of the closed box. This is the neighborhood
regularity explicitly stated above; the theorem does not construct an ambient extension from
Evans's data or require regularity elsewhere.

The ambient space is `Fin (n + 1) → ℝ`, with its coordinate norm and product Lebesgue measure,
and the derivatives are Fréchet derivatives applied to coordinate vectors. No norm occurs in
the identity. The prose relabels Lean's coordinates $0,\ldots,n$ as $1,\ldots,n+1$. The
signature uses no project-specific definition. Its boundary is exactly `frontier (Icc a b)`,
not a Sobolev trace or an almost-everywhere boundary condition. Only $u$ must vanish there;
$v$ has no boundary-value restriction.

The integration domain is the closed box rather than its interior; their volume integrals
agree when the box is nondegenerate. The theorem also permits collapsed sides, in which case
the box has empty interior and zero ambient volume, and the boundary condition requires $u$
to vanish on the whole box. The one-dimensional case is included. Neighborhood regularity
makes the derivatives genuine and the volume integrands continuous and integrable on the
compact box. The vanished boundary integrands are integrable as well. The zero-volume cases
are actual degenerate cases, not failures of integrability hidden by Lean's total integral.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.BoxIntegrationByParts`

**Lean:** `AnalysisBase.Domains.box_integration_by_parts_zero_boundary`, in `AnalysisBase.Domains.BoxIntegrationByParts`

```lean
AnalysisBase.Domains.box_integration_by_parts_zero_boundary {n : ℕ} {a b : Fin (n + 1) → ℝ}
  (hle : a ≤ b) {u v : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)
  (hv : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 v x) (hu_bdry : ∀ x ∈ frontier (Set.Icc a b), u x = 0)
  (i : Fin (n + 1)) :
  ∫ (x : Fin (n + 1) → ℝ) in Set.Icc a b, u x * (fderiv ℝ v x) (Pi.single i 1) =
    -∫ (x : Fin (n + 1) → ℝ) in Set.Icc a b, v x * (fderiv ℝ u x) (Pi.single i 1)
```

**Proof record:** [[Box-Integration-By-Parts-Zero-Boundary.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
