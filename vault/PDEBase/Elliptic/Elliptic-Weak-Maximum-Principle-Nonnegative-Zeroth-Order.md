---
type: "theorem"
title: "Weak maximum principle with $c \\ge 0$"
summary: "A nonnegative zeroth-order coefficient bounds subsolutions by the positive boundary part and supersolutions by the negative boundary part."
tags: ["pde", "elliptic", "maximum-principles"]
aliases: []
lean: ["PDEBase.Elliptic.weak_maximum_principle_nonneg_zeroth_order"]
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
Let $u:\mathbb{R}^n\to\mathbb{R}$ be twice continuously differentiable on $U$ and continuous
on $\overline U$. For $x\in U$, set
$$
Lu(x)=-\sum_{i,j=1}^n a^{ij}(x)\frac{\partial^2u}{\partial x_i\partial x_j}(x)
+\sum_{i=1}^n b^i(x)\frac{\partial u}{\partial x_i}(x)+c(x)u(x),
$$
and write $u^+(x)=\max\{u(x),0\}$ and $u^-(x)=\max\{-u(x),0\}$.
Both of the following assertions hold.

If $Lu\le 0$ throughout $U$, there is $y\in\partial U$ such that
$u(x)\le u^+(y)$ for every $x\in\overline U$, and
$$
\sup_{x\in\overline U}u(x)\le\sup_{x\in\partial U}u^+(x).
$$
If $Lu\ge 0$ throughout $U$, there is $y\in\partial U$ such that
$-u^-(y)\le u(x)$ for every $x\in\overline U$, and
$$
-\sup_{x\in\partial U}u^-(x)\le\inf_{x\in\overline U}u(x).
$$

## Why it matters

The positive and negative boundary parts give the correct bounds when the operator includes a
nonnegative reaction term. These bounds yield comparison and
[[Elliptic-Classical-Dirichlet-Uniqueness]].

## Proof idea

Choose a point $y$ maximizing $u$ on the compact boundary and put $K=\max\{u(y),0\}$.
On the open subset of $U$ where $u>K$, the product $cu$ is nonnegative, so $Lu\le 0$ implies that the
operator with the zeroth-order term removed also sends $u$ to a nonpositive function.
Apply [[Elliptic-Weak-Maximum-Principle]] there: every boundary value is at most $K$, giving
a contradiction if $u>K$ anywhere. Apply the upper bound to $-u$ for the lower bound.
Compactness and continuity justify the real supremum and infimum inequalities.

## Fidelity

Evans, *Partial Differential Equations*, second edition, §6.4.1, Theorem 2, printed
pp. 346–347, uses the same operator sign and the same nonnegative positive and negative parts.
Lean makes positive dimension, nonemptiness and uniform pointwise coefficient bounds explicit,
and adds boundary witnesses alongside the supremum/infimum inequalities. These are boundary
bounds, not a claim that $u$ itself attains its extrema on the boundary. Evans's earlier
almost-everywhere ellipticity condition is equivalent to the pointwise condition here because
the coefficients are continuous on the open set.

Gilbarg and Trudinger (2001), Corollary 3.2, printed p. 33, follows their Theorem 3.1 on p. 32.
Their operator has a positive second-order sign and requires a nonpositive zeroth-order
coefficient: use $-L$ to compare the statements. They write $u^-=\min\{u,0\}$, whereas this
statement uses $u^-=\max\{-u,0\}$ and therefore negates its boundary supremum. Their standing
setting has $n\ge 2$ and a connected domain, and bounds $|b^i|/\lambda$ for the least principal
eigenvalue $\lambda(x)$. Lean allows $n=1$ and disconnected open sets, but its continuity,
coefficient bounds and fixed positive ellipticity constant impose stronger coefficient
conditions. No boundary smoothness is assumed.

Lean uses globally defined functions with regularity only on the specified sets, and expands
the operator into Mathlib Fréchet derivatives at standard basis vectors. Openness and $C^2$
regularity exclude derivative fallback values; compactness and nonemptiness justify the real
suprema and infima. No project definitions occur in the signature. The continuity assumptions
and bounds on $a^{ij}$ and $c$ are retained even though the existing proof does not use them.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Elliptic.WeakMaximumPrinciple`

**Lean:** `PDEBase.Elliptic.weak_maximum_principle_nonneg_zeroth_order`, in `PDEBase.Elliptic.WeakMaximumPrinciple`

```lean
PDEBase.Elliptic.weak_maximum_principle_nonneg_zeroth_order {n : ℕ} (hn : 0 < n)
  {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
  (hUne : U.Nonempty) {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
  {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n) → ℝ} {θ : ℝ} (hθ : 0 < θ)
  (ha_cont : ∀ (i j : Fin n), ContinuousOn (fun x => a x i j) U)
  (hb_cont : ∀ (i : Fin n), ContinuousOn (fun x => b x i) U) (hc_cont : ContinuousOn c U)
  (ha_bdd : ∃ A, ∀ x ∈ U, ∀ (i j : Fin n), |a x i j| ≤ A)
  (hb_bdd : ∃ B, ∀ x ∈ U, ∀ (i : Fin n), |b x i| ≤ B) (hc_bdd : ∃ C, ∀ x ∈ U, |c x| ≤ C)
  (hsymm : ∀ x ∈ U, ∀ (i j : Fin n), a x i j = a x j i)
  (hell : ∀ x ∈ U, ∀ (ξ : Fin n → ℝ), θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
  (hc_nonneg : ∀ x ∈ U, 0 ≤ c x) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u U)
  (huc : ContinuousOn u (closure U)) :
  ((∀ x ∈ U,
        -∑ i,
                  ∑ j,
                    a x i j *
                      ((fderiv ℝ (fderiv ℝ u) x) (EuclideanSpace.single i 1))
                        (EuclideanSpace.single j 1) +
              ∑ i, b x i * (fderiv ℝ u x) (EuclideanSpace.single i 1) +
            c x * u x ≤
          0) →
      (∃ y ∈ frontier U, ∀ x ∈ closure U, u x ≤ max (u y) 0) ∧
        sSup (u '' closure U) ≤ sSup ((fun x => max (u x) 0) '' frontier U)) ∧
    ((∀ x ∈ U,
        0 ≤
          -∑ i,
                  ∑ j,
                    a x i j *
                      ((fderiv ℝ (fderiv ℝ u) x) (EuclideanSpace.single i 1))
                        (EuclideanSpace.single j 1) +
              ∑ i, b x i * (fderiv ℝ u x) (EuclideanSpace.single i 1) +
            c x * u x) →
      (∃ y ∈ frontier U, ∀ x ∈ closure U, -max (-u y) 0 ≤ u x) ∧
        -sSup ((fun x => max (-u x) 0) '' frontier U) ≤ sInf (u '' closure U))
```

**Proof record:** [[Elliptic-Weak-Maximum-Principle-Nonnegative-Zeroth-Order.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
