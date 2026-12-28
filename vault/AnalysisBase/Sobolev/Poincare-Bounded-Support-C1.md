---
type: "theorem"
title: "Poincaré inequality for $C^1$ functions compactly supported in a bounded open set"
summary: "For every exponent in [1, ∞], the derivative controls the Lebesgue norm of a C¹ function compactly supported in a bounded open set of positive dimension."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.poincare_bounded_support_c1"]
challenge: "Challenges.AnalysisBase.Sobolev.SobolevInequalitiesC1"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude", "codex"]
---

## Statement

Let $n\ge1$ be an integer, let $U\subseteq\mathbb R^n$ be bounded and open, and
let $1\le p\le\infty$. There is a real constant $C>0$, depending on $n,U,p$ but
not on $u$, such that every continuously differentiable function
$u:\mathbb R^n\to\mathbb R$ whose topological support
$\overline{\{x:u(x)\ne0\}}$ is compact and contained in $U$ satisfies
$$
\|u\|_{L^p(U)}\le C\|Du\|_{L^p(U)},
$$
which for $p=\infty$ reads $\|u\|_{L^\infty(U)}\le C\|Du\|_{L^\infty(U)}$.
The norms use Lebesgue measure restricted to $U$. The Fréchet derivative $Du(x)$
has its operator norm for the Euclidean norm on $\mathbb R^n$, equal here to the
Euclidean norm of the gradient.

## Why it matters

The estimate controls the function by its derivative under a compact support
condition. Unlike the $q=p$ case of [[Sobolev-Bounded-Support-C1]], it also
covers $p\ge n$ and dimension one. It is a starting point for coercivity on
spaces with zero boundary values.

## Proof idea

For nonempty $U$, fix a point of $U$ and enclose $U$ in a slab of width
$2\operatorname{diam}(U)$ centered at that point in one coordinate direction.
Apply the fundamental theorem of calculus and Hölder's inequality on each coordinate line, then
integrate the resulting $p$th-power estimate over the remaining coordinates.
Bound the directional derivative by the operator norm of $Du$ and use the
support condition to identify global and restricted norms. The proof takes
$C=2\operatorname{diam}(U)+1$; the empty-set case is immediate.

For $p=\infty$ the argument is pointwise. The derivative is continuous, so $\|Du(z)\|$ is
bounded at every point $z$ by its essential supremum, because Lebesgue measure charges open
sets. For $x$ in the support, the point $y=x+t e_1$ with $t=b+1-x_1$ lies outside the slab, so
$u(y)=0$ and $|t|\le 2\operatorname{diam}(U)+1$. The mean value theorem on the segment from $x$
to $y$ gives $|u(x)|\le(2\operatorname{diam}(U)+1)\|Du\|_{L^\infty}$, and points outside the
support have $u=0$. The same constant serves every exponent.

## Fidelity

Brezis (2011), Corollary 9.19, printed p. 290, gives Poincaré's inequality for
$W^{1,p}_0(U)$ on a bounded open set, stated for $1\le p<\infty$. This declaration only treats globally
$C^1$ real-valued functions with compact topological support contained in $U$;
it does not assert the result for arbitrary weakly differentiable functions
with zero boundary values. No regularity of the boundary, connectedness or
nonemptiness is assumed. The exponent $p=1$ is included. The endpoint $p=\infty$ is ours: the source states
$p<\infty$ for $W^{1,p}_0(U)$, and the Lean statement allows $1\le p\le\infty$ only for
the $C^1$ compact-support case, where the argument along one coordinate axis works pointwise.
The constant $2\operatorname{diam}(U)+1$ is the same for all exponents.

The explicit hypothesis $n>0$ matches the source's positive-dimensional
setting. Without it the one-point space $\mathbb R^0$ with $U=\mathbb R^0$ and
$u=1$ would have norm one and zero derivative, so the estimate would be false.

The proposal describes dependence only on $n,p,\operatorname{diam}(U)$, and the
proof chooses $2\operatorname{diam}(U)+1$. The declaration itself only asserts
existence after fixing $n,U,p$, without a uniformity statement over sets of
equal diameter. The Statement records exactly that quantifier order.

Lean uses `volume.restrict U` and the closed support condition `tsupport u ⊆ U`.
Its exponents and `eLpNorm` values lie in $[0,\infty]$, and `p = ⊤` is allowed,
where `eLpNorm` is the essential supremum. Continuous differentiability makes `fderiv ℝ u` the actual derivative
and compact support makes both norms finite. The derivative's Euclidean
operator norm is the Euclidean gradient norm. There are no project-defined
predicates in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.SobolevInequalitiesC1`

**Lean:** `AnalysisBase.Sobolev.poincare_bounded_support_c1`, in `AnalysisBase.Sobolev.SobolevInequalitiesC1`

```lean
AnalysisBase.Sobolev.poincare_bounded_support_c1 {n : ℕ} (hn : 0 < n)
  {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
  {p : ENNReal} (hp : 1 ≤ p) :
  ∃ C,
    0 < C ∧
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
        ContDiff ℝ 1 u →
          HasCompactSupport u →
            tsupport u ⊆ U →
              MeasureTheory.eLpNorm u p (MeasureTheory.volume.restrict U) ≤
                ENNReal.ofReal C *
                  MeasureTheory.eLpNorm (fderiv ℝ u) p (MeasureTheory.volume.restrict U)
```

**Proof record:** [[Poincare-Bounded-Support-C1.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
