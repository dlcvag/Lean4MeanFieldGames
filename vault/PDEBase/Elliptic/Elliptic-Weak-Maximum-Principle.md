---
type: "theorem"
title: "Weak maximum principle for classical elliptic equations"
summary: "With no zeroth-order term, classical subsolutions attain their maximum on the boundary and supersolutions attain their minimum there."
tags: ["pde", "elliptic", "maximum-principles"]
aliases: []
lean: ["PDEBase.Elliptic.weak_maximum_principle"]
challenge: "Challenges.PDEBase.Elliptic.WeakMaximumPrinciple"
sources: ["evansPartialDifferentialEquations2010", "GilTru"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $n\ge 1$ be an integer and let $U\subseteq\mathbb{R}^n$ be bounded, nonempty and open.
Let $a^{ij},b^i:\mathbb{R}^n\to\mathbb{R}$, for $1\le i,j\le n$, be continuous on $U$.
Assume there are real constants $A,B$ such that
$$
\lvert a^{ij}(x)\rvert\le A,\qquad \lvert b^i(x)\rvert\le B
\qquad (x\in U,\ 1\le i,j\le n).
$$
Suppose $a^{ij}(x)=a^{ji}(x)$ on $U$, and fix $\theta>0$ such that
$$
\theta\sum_{i=1}^n\xi_i^2
\le\sum_{i,j=1}^n a^{ij}(x)\xi_i\xi_j
\qquad (x\in U,\ \xi\in\mathbb{R}^n).
$$
Let $u:\mathbb{R}^n\to\mathbb{R}$ be twice continuously differentiable on $U$ and continuous
on $\overline U$. For $x\in U$, set
$$
Lu(x)=-\sum_{i,j=1}^n a^{ij}(x)\frac{\partial^2u}{\partial x_i\partial x_j}(x)
+\sum_{i=1}^n b^i(x)\frac{\partial u}{\partial x_i}(x).
$$
Both of the following assertions hold.

If $Lu\le 0$ throughout $U$, there is $y\in\partial U$ such that
$u(x)\le u(y)$ for every $x\in\overline U$, and
$$
\sup_{x\in\overline U}u(x)=\sup_{x\in\partial U}u(x).
$$
If $Lu\ge 0$ throughout $U$, there is $y\in\partial U$ such that
$u(y)\le u(x)$ for every $x\in\overline U$, and
$$
\inf_{x\in\overline U}u(x)=\inf_{x\in\partial U}u(x).
$$

## Why it matters

The principle controls an elliptic solution by its boundary data. It is the starting point for
[[Elliptic-Weak-Maximum-Principle-Nonnegative-Zeroth-Order]] and
[[Elliptic-Classical-Dirichlet-Uniqueness]].

## Proof idea

At an interior maximum the gradient vanishes and the Hessian is negative semidefinite, so
ellipticity gives $Lu\ge 0$. Add a small positive multiple of $e^{\lambda x_1}$, with $\lambda$
large enough that its image under $L$ is strictly negative. The perturbed function cannot have
an interior maximum, so compactness places its maximum on the boundary. Let the perturbation
size tend to zero. Apply the same argument to $-u$ for the minimum statement; boundary
attainment then gives the supremum and infimum identities.

## Fidelity

Evans, *Partial Differential Equations*, second edition, §6.4.1, Theorem 1, printed
pp. 344–345 (proof through p. 346), gives the maximum and minimum principles with the same
operator sign. Lean makes positive dimension, nonemptiness and uniform pointwise coefficient
bounds explicit. Its boundary witnesses and real supremum/infimum identities express the
source's extrema using compactness. Evans's earlier definition of ellipticity is almost
everywhere; here it is pointwise, equivalently under continuity on an open set.

Gilbarg and Trudinger (2001), Theorem 3.1, printed p. 32, uses a positive second-order sign.
Comparing with $-L$ reverses the drift and the differential inequalities. Their standing
setting has $n\ge 2$ and a connected domain, whereas this statement allows $n=1$ and disconnected
open sets. Their coefficient hypothesis bounds $|b^i|/\lambda$, where $\lambda(x)$ is the
least eigenvalue of the principal matrix. Continuous bounded coefficients and a fixed positive
ellipticity constant are stronger coefficient assumptions; this is not their full generality.

The global functions in Lean carry regularity only on the indicated sets; no boundary
smoothness or global differentiability is assumed. Coordinate derivatives use Mathlib's
Fréchet derivatives evaluated at standard basis vectors. Openness and twice continuous
differentiability ensure these are actual derivatives, and compactness prevents the real
suprema and infima from being default values. There are no project definitions in the
signature requiring definition-note links. Coefficient continuity and the bound on $a^{ij}$
remain hypotheses although the existing proof uses neither; the drift bound is used.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Elliptic.WeakMaximumPrinciple`

**Lean:** `PDEBase.Elliptic.weak_maximum_principle`, in `PDEBase.Elliptic.WeakMaximumPrinciple`

```lean
PDEBase.Elliptic.weak_maximum_principle {n : ℕ} (hn : 0 < n) {U : Set (EuclideanSpace ℝ (Fin n))}
  (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
  {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
  {θ : ℝ} (hθ : 0 < θ) (ha_cont : ∀ (i j : Fin n), ContinuousOn (fun x => a x i j) U)
  (hb_cont : ∀ (i : Fin n), ContinuousOn (fun x => b x i) U)
  (ha_bdd : ∃ A, ∀ x ∈ U, ∀ (i j : Fin n), |a x i j| ≤ A)
  (hb_bdd : ∃ B, ∀ x ∈ U, ∀ (i : Fin n), |b x i| ≤ B)
  (hsymm : ∀ x ∈ U, ∀ (i j : Fin n), a x i j = a x j i)
  (hell : ∀ x ∈ U, ∀ (ξ : Fin n → ℝ), θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
  {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u U) (huc : ContinuousOn u (closure U)) :
  ((∀ x ∈ U,
        -∑ i,
                ∑ j,
                  a x i j *
                    ((fderiv ℝ (fderiv ℝ u) x) (EuclideanSpace.single i 1))
                      (EuclideanSpace.single j 1) +
            ∑ i, b x i * (fderiv ℝ u x) (EuclideanSpace.single i 1) ≤
          0) →
      (∃ y ∈ frontier U, ∀ x ∈ closure U, u x ≤ u y) ∧
        sSup (u '' closure U) = sSup (u '' frontier U)) ∧
    ((∀ x ∈ U,
        0 ≤
          -∑ i,
                ∑ j,
                  a x i j *
                    ((fderiv ℝ (fderiv ℝ u) x) (EuclideanSpace.single i 1))
                      (EuclideanSpace.single j 1) +
            ∑ i, b x i * (fderiv ℝ u x) (EuclideanSpace.single i 1)) →
      (∃ y ∈ frontier U, ∀ x ∈ closure U, u y ≤ u x) ∧
        sInf (u '' closure U) = sInf (u '' frontier U))
```

**Proof record:** [[Elliptic-Weak-Maximum-Principle.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
