---
type: "theorem"
title: "Uniqueness for the classical elliptic Dirichlet problem"
summary: "Classical solutions with the same right-hand side and boundary values agree when the zeroth-order coefficient is nonnegative."
tags: ["pde", "elliptic", "dirichlet-problem"]
aliases: []
lean: ["PDEBase.Elliptic.classical_dirichlet_uniqueness"]
challenge: "Challenges.PDEBase.Elliptic.WeakMaximumPrinciple"
sources: ["evansPartialDifferentialEquations2010", "GilTru"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $n\ge 1$ be an integer and let $U\subseteq\mathbb{R}^n$ be bounded, nonempty and open.
Let $a^{ij},b^i,c:\mathbb{R}^n\to\mathbb{R}$, for $1\le i,j\le n$, be continuous on $U$.
Assume there are real constants $A,B,C$ such that
$$
\lvert a^{ij}(x)\rvert\le A,\qquad \lvert b^i(x)\rvert\le B,\qquad \lvert c(x)\rvert\le C
\qquad (x\in U,\ 1\le i,j\le n).
$$
Suppose $a^{ij}(x)=a^{ji}(x)$ and $c(x)\ge 0$ on $U$, and fix $\theta>0$ such that
$$
\theta\sum_{i=1}^n\xi_i^2
\le\sum_{i,j=1}^n a^{ij}(x)\xi_i\xi_j
\qquad (x\in U,\ \xi\in\mathbb{R}^n).
$$
For a twice continuously differentiable function $v$ on $U$, set
$$
Lv(x)=-\sum_{i,j=1}^n a^{ij}(x)\frac{\partial^2v}{\partial x_i\partial x_j}(x)
+\sum_{i=1}^n b^i(x)\frac{\partial v}{\partial x_i}(x)+c(x)v(x)
\qquad (x\in U).
$$
Let $f:\mathbb{R}^n\to\mathbb{R}$ be any function, and let
$u_1,u_2:\mathbb{R}^n\to\mathbb{R}$ be twice continuously differentiable on $U$ and
continuous on $\overline U$. If
$$
Lu_1(x)=f(x)=Lu_2(x)\quad(x\in U),\qquad
u_1(x)=u_2(x)\quad(x\in\partial U),
$$
then $u_1(x)=u_2(x)$ for every $x\in\overline U$.

## Why it matters

Once a classical solution exists, its right-hand side and boundary values determine it
uniquely. This is the uniqueness part of the classical elliptic Dirichlet problem.

## Proof idea

Subtract the two equations. Linearity gives $L(u_1-u_2)=0$ in $U$, and the difference vanishes
on the boundary. The upper and lower bounds of
[[Elliptic-Weak-Maximum-Principle-Nonnegative-Zeroth-Order]] force the difference to be both
nonpositive and nonnegative on $\overline U$.

## Fidelity

This is the uniqueness consequence of Evans, *Partial Differential Equations*, second edition,
§6.4.1, Theorem 2, printed pp. 346–347, also following from the boundary estimate in remark
(13), p. 347. It is not a separately numbered Evans corollary. The operator sign agrees with
Evans. Lean explicitly assumes positive dimension, nonemptiness and uniform pointwise
coefficient bounds. Its pointwise ellipticity agrees with Evans's earlier almost-everywhere
formulation under continuity on the open set.

Gilbarg and Trudinger (2001), Theorem 3.3, printed p. 33, states uniqueness and also comparison;
this declaration records only uniqueness. Their positive second-order sign and nonpositive
zeroth-order coefficient correspond to $-L$. Their standing $n\ge 2$, connected-domain
setting is extended here to $n=1$ and arbitrary nonempty bounded open sets. Conversely, Lean's
continuous bounded coefficients and fixed positive ellipticity constant are stronger than
their ellipticity and bounded-ratio condition $|b^i|/\lambda$, where $\lambda(x)$ is the least
principal eigenvalue. Equality is explicitly concluded on the closure, using the prescribed
boundary equality as well as interior uniqueness.

There is no separate boundary datum $g$: the premise directly equates the two boundary
values. The right-hand side $f$ is arbitrary; no regularity of $f$ and no existence of solutions
are asserted. All functions are globally defined, but regularity is required only on $U$ and
its closure as stated; no boundary smoothness is assumed. The coordinate operator uses only
Mathlib definitions, so no project definition-note links are needed. Openness and $C^2$
regularity make the Fréchet derivatives genuine. The continuity hypotheses and bounds on
$a^{ij}$ and $c$ remain part of the contract although the existing proof does not use them.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Elliptic.WeakMaximumPrinciple`

**Lean:** `PDEBase.Elliptic.classical_dirichlet_uniqueness`, in `PDEBase.Elliptic.WeakMaximumPrinciple`

```lean
PDEBase.Elliptic.classical_dirichlet_uniqueness {n : ℕ} (hn : 0 < n)
  {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
  (hUne : U.Nonempty) {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
  {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {c f : EuclideanSpace ℝ (Fin n) → ℝ} {θ : ℝ}
  (hθ : 0 < θ) (ha_cont : ∀ (i j : Fin n), ContinuousOn (fun x => a x i j) U)
  (hb_cont : ∀ (i : Fin n), ContinuousOn (fun x => b x i) U) (hc_cont : ContinuousOn c U)
  (ha_bdd : ∃ A, ∀ x ∈ U, ∀ (i j : Fin n), |a x i j| ≤ A)
  (hb_bdd : ∃ B, ∀ x ∈ U, ∀ (i : Fin n), |b x i| ≤ B) (hc_bdd : ∃ C, ∀ x ∈ U, |c x| ≤ C)
  (hsymm : ∀ x ∈ U, ∀ (i j : Fin n), a x i j = a x j i)
  (hell : ∀ x ∈ U, ∀ (ξ : Fin n → ℝ), θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
  (hc_nonneg : ∀ x ∈ U, 0 ≤ c x) {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₁ : ContDiffOn ℝ 2 u₁ U)
  (hu₂ : ContDiffOn ℝ 2 u₂ U) (hu₁c : ContinuousOn u₁ (closure U))
  (hu₂c : ContinuousOn u₂ (closure U))
  (hsol₁ :
    ∀ x ∈ U,
      -∑ i,
                ∑ j,
                  a x i j *
                    ((fderiv ℝ (fderiv ℝ u₁) x) (EuclideanSpace.single i 1))
                      (EuclideanSpace.single j 1) +
            ∑ i, b x i * (fderiv ℝ u₁ x) (EuclideanSpace.single i 1) +
          c x * u₁ x =
        f x)
  (hsol₂ :
    ∀ x ∈ U,
      -∑ i,
                ∑ j,
                  a x i j *
                    ((fderiv ℝ (fderiv ℝ u₂) x) (EuclideanSpace.single i 1))
                      (EuclideanSpace.single j 1) +
            ∑ i, b x i * (fderiv ℝ u₂ x) (EuclideanSpace.single i 1) +
          c x * u₂ x =
        f x)
  (hbd : ∀ x ∈ frontier U, u₁ x = u₂ x) (x : EuclideanSpace ℝ (Fin n)) : x ∈ closure U → u₁ x = u₂ x
```

**Proof record:** [[Elliptic-Classical-Dirichlet-Uniqueness.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
