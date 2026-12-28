---
type: "theorem"
title: "Classical-to-weak Poisson identity on a box"
summary: "A classical Poisson solution satisfies the integral identity against every continuously differentiable test function that vanishes on the box boundary."
tags: ["analysis", "domains", "poisson-equation"]
aliases: []
lean: ["AnalysisBase.Domains.box_poisson_weak_formulation"]
challenge: "Challenges.AnalysisBase.Domains.BoxGreen"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $n$ be a nonnegative integer, set $d=n+1$, and let $a,b\in\mathbb{R}^d$ satisfy
$a_i\le b_i$ for every $i$. Write $Q=\prod_{i=1}^d[a_i,b_i]$, allowing zero side
lengths. Let $u,f:\mathbb{R}^d\to\mathbb{R}$, with $u$ of class $C^2$ on an open
neighbourhood of $Q$. Write $\partial_i w(x)=Dw(x)[e_i]$ for the ambient derivative,
where $e_i$ is the $i$th coordinate vector, and
$\Delta u=\sum_{i=1}^d\partial_i(\partial_i u)$.
Suppose
$$
-\Delta u(x)=f(x)\qquad\text{for every }x\in Q.
$$
For every $\varphi:\mathbb{R}^d\to\mathbb{R}$ of class $C^1$ on an open
neighbourhood of $Q$ such that $\varphi(x)=0$ at every point of the topological
boundary $\partial Q$, one has
$$
\int_Q\sum_{i=1}^d\partial_i u(x)\,\partial_i\varphi(x)\,dx
=\int_Q f(x)\varphi(x)\,dx.
$$
Both integrals use $d$-dimensional product Lebesgue measure. No boundary condition
on $u$ is assumed.

## Why it matters

This is the classical integration by parts step that motivates the weak formulation
of Poisson's equation. The test function's boundary values remove the face terms
in [[Box-Green-First-Identity]].

## Proof idea

Apply [[Box-Green-First-Identity]] with first factor $\varphi$ and second factor
$u$. Every upper and lower face point lies in the topological boundary of the
closed box, even when a side length is zero, so each boundary integrand vanishes.
Substitute $-\Delta u=f$ and commute scalar factors.

## Fidelity

Evans, *Partial Differential Equations*, second edition (2010), §6.1.2, the unnumbered
motivation for the definition of weak solution, equation (7), printed p. 314; the
operator and boundary problem are set up in §6.1.1, printed pp. 311-313, on a bounded
open set $U$. This is the
case $L=-\Delta$ with $a^{ij}=\delta_{ij}$, $b^i=0$ and $c=0$. There is no numbered
theorem for this step. The formalization uses a closed coordinate box and its
topological boundary, including degenerate boxes, and assumes the equation at every
point of the closed box, including its boundary.

The source first tests with $C_c^\infty(U)$ functions, then passes by density to
$H_0^1(U)$. Lean instead proves the identity directly for ambient $C^1$ test functions
vanishing on the boundary and ambient $C^2$ solutions. It asserts neither a density
argument nor membership in a Sobolev space. The boundary condition $u=0$ in the
source problem is absent from Lean; only $\varphi$ must vanish on the boundary.
Thus this is the classical integral implication, not the full Dirichlet weak-solution
definition in (9). Although the source assumes $f\in L^2(U)$, Lean has no separate
regularity assumption on $f$: its equality to $-\Delta u$ on the compact box already
makes its restriction continuous and integrable; values outside the box are unrestricted.

The ambient type is `Fin (n + 1) → ℝ`, with coordinate `fderiv` expressions for
the derivatives and Laplacian, and `frontier (Icc a b)` for the boundary. The
`ContDiffAt` assumptions require regularity on an ambient neighbourhood, unlike
Evans's continuous-extension convention for $C^k(\overline U)$ on printed p. 702.
No project definition occurs in the signature. The regularity hypotheses ensure
actual derivatives and integrability of both integrands, so neither side uses a
fallback zero value. A degenerate box has zero volume and the identity still holds.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.BoxGreen`

**Lean:** `AnalysisBase.Domains.box_poisson_weak_formulation`, in `AnalysisBase.Domains.BoxGreen`

```lean
AnalysisBase.Domains.box_poisson_weak_formulation {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
  {u f φ : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 u x)
  (hf :
    ∀ x ∈ Set.Icc a b,
      -∑ i, (fderiv ℝ (fun y => (fderiv ℝ u y) (Pi.single i 1)) x) (Pi.single i 1) = f x)
  (hφ : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 φ x) (hφ_bdry : ∀ x ∈ frontier (Set.Icc a b), φ x = 0) :
  ∫ (x : Fin (n + 1) → ℝ) in Set.Icc a b,
      ∑ i, (fderiv ℝ u x) (Pi.single i 1) * (fderiv ℝ φ x) (Pi.single i 1) =
    ∫ (x : Fin (n + 1) → ℝ) in Set.Icc a b, f x * φ x
```

**Proof record:** [[Box-Poisson-Weak-Formulation.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
