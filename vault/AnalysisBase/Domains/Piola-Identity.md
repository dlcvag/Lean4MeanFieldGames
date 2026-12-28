---
type: "theorem"
title: "Piola identity"
summary: "Each row of the cofactor matrix of the Jacobian of a C^2 map is divergence free."
tags: ["analysis", "domains", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.piola_identity"]
challenge: "Challenges.AnalysisBase.Domains.TorusVectorCalculus"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $Y:\mathbb R^d\to\mathbb R^d$ be of class $C^2$ and $J(a)=(\partial_cY_r(a))_{r,c}$ its Jacobian matrix, with the coordinate derivative $\partial_c$ of [[Smooth-Periodic-Function]]. Write $\operatorname{adj}J$ for the adjugate (the transpose of the cofactor matrix), so $(\operatorname{adj}J)_{ji}$ is the cofactor of the entry $(i,j)$. Then for every point $x$ and every row index $i$
$$\sum_{j=1}^d\partial_j\big((\operatorname{adj}J)_{ji}\big)(x)=0 .$$

## Why it matters

This is the classical Piola identity $\operatorname{div}\operatorname{cof}DY=0$, which makes the push-forward of a flux by a smooth map divergence free and underlies change of variables in transport and mass-coordinate arguments; it is used with the calculus of [[Torus-Eulerian-Calculus]] on the periodic cell.

## Proof idea

Expand the adjugate entry as a signed sum over permutations of products of $d-1$ entries of $J$, differentiate with the product rule, and pair the terms indexed by $\sigma$ and $\sigma\circ(i\,r)$. They cancel because the sign flips and $\partial_{\sigma(r)}J_{r\sigma(i)}=\partial_{\sigma(i)}J_{r\sigma(r)}$ by symmetry of mixed second derivatives of $Y_r$.

## Fidelity

The identity is classical; no source in the bibliography prints it, so it is a project lemma here. The Lean assumes $Y$ of class $C^2$ on all of $\mathbb R^d$, which makes every entry of $J$ of class $C^1$ and rules out the junk value $0$ of `partialDeriv`. The index convention is `(J a).adjugate j i`, the $(j,i)$ entry of the adjugate, summed over the derivative index $j$. Vacuity check: the hypothesis holds for every $C^2$ map, such as $Y(a)=(a_1+a_2^2,a_2)$ in $d=2$, whose adjugate $\begin{pmatrix}1&-2a_2\\0&1\end{pmatrix}$ is not constant, so the identity is not an empty consequence of a constant Jacobian.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.TorusVectorCalculus`

**Lean:** `AnalysisBase.Domains.piola_identity`, in `AnalysisBase.Domains.TorusVectorCalculus`

```lean
AnalysisBase.Domains.piola_identity {d : ℕ}
  {Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hY : ContDiff ℝ 2 Y)
  (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
  have J := fun a =>
    Matrix.of fun r c => AnalysisBase.Domains.partialDeriv c (fun y => (Y y).ofLp r) a;
  ∑ j, AnalysisBase.Domains.partialDeriv j (fun a => (J a).adjugate j i) x = 0
```

**Proof record:** [[Piola-Identity.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
<!-- generated:end -->
