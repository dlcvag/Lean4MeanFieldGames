---
type: "theorem"
title: "Sobolev inequality for $C^1$ functions compactly supported in a bounded open set"
summary: "On a bounded open set, the derivative controls every Lebesgue norm up to the critical Sobolev exponent for compactly supported C¹ functions."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.sobolev_bounded_support_c1"]
challenge: "Challenges.AnalysisBase.Sobolev.SobolevInequalitiesC1"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $n$ be a natural number, let $U\subseteq\mathbb R^n$ be bounded and open, and
let
$$
1\le p < n,\qquad p^*=\frac{np}{n-p},\qquad 1\le q\le p^*.
$$
There is a real constant $C>0$, depending on $n,U,p,q$ but not on $u$, such that
every continuously differentiable function $u:\mathbb R^n\to\mathbb R$ whose
topological support $\overline{\{x:u(x)\ne0\}}$ is compact and contained in $U$
satisfies
$$
\|u\|_{L^q(U)}\le C\|Du\|_{L^p(U)}.
$$
The norms use Lebesgue measure restricted to $U$. The Fréchet derivative $Du(x)$
has its operator norm for the Euclidean norm on $\mathbb R^n$, equal here to the
Euclidean norm of the gradient.

## Why it matters

This gives estimates below the critical exponent for test functions supported
inside a bounded domain, without any regularity assumption on its boundary.
The case $q=p$ is the subcritical case of [[Poincare-Bounded-Support-C1]].

## Proof idea

Use [[Gagliardo-Nirenberg-Sobolev-C1]], then apply finite-measure exponent
inclusion on $U$ with factor $|U|^{1/q-1/p^*}$. Both $u$ and $Du$ vanish outside
the topological support of $u$, so their restricted and global norms agree.
The proof chooses $C=C_0|U|^{1/q-1/p^*}+1$ to keep the constant positive,
including when $U$ is empty.

## Fidelity

Evans (2010), §5.6.1, Theorem 3, printed p. 279, is the zero-boundary Sobolev
inequality on a bounded open set. The Lean result is its restriction to
globally $C^1$ functions with compact topological support contained in $U$;
it does not quantify over arbitrary $W^{1,p}_0(U)$ functions. No boundary
smoothness or nonemptiness of $U$ is assumed.

The proposal describes dependence on $U$ only through its measure. The proof
does choose such a constant, but the declaration quantifies $U$ before the
existential constant and states no uniformity over sets of equal measure.
The Statement therefore permits dependence on $U$ itself.

Lean uses `volume.restrict U`, `tsupport u ⊆ U` and `HasCompactSupport u`; the
support condition is containment of the closed topological support, not merely
vanishing almost everywhere outside $U$. The derivative is `fderiv ℝ u` with
the Euclidean operator norm. Exponents and norms are extended nonnegative
values, but $1\le p<n$ and $1\le q\le p^*$ force $n\ge2$ and finite positive
$p,q,p^*$. All norms are finite by continuous differentiability and compact
support, and $n-p>0$. There are no project-defined predicates in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.SobolevInequalitiesC1`

**Lean:** `AnalysisBase.Sobolev.sobolev_bounded_support_c1`, in `AnalysisBase.Sobolev.SobolevInequalitiesC1`

```lean
AnalysisBase.Sobolev.sobolev_bounded_support_c1 {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
  (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) {p q : ENNReal} (hp : 1 ≤ p) (hpn : p < ↑n)
  (hq : 1 ≤ q) (hq_le : q ≤ ↑n * p / (↑n - p)) :
  ∃ C,
    0 < C ∧
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
        ContDiff ℝ 1 u →
          HasCompactSupport u →
            tsupport u ⊆ U →
              MeasureTheory.eLpNorm u q (MeasureTheory.volume.restrict U) ≤
                ENNReal.ofReal C *
                  MeasureTheory.eLpNorm (fderiv ℝ u) p (MeasureTheory.volume.restrict U)
```

**Proof record:** [[Sobolev-Bounded-Support-C1.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
