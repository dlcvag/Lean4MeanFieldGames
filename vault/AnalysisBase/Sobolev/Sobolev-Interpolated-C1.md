---
type: "theorem"
title: "Interpolated Sobolev inequality for compactly supported $C^1$ functions"
summary: "The Lebesgue norm at any exponent between p and its Sobolev conjugate is controlled by the p norms of a compactly supported C¹ function and its derivative."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.sobolev_interpolated_c1"]
challenge: "Challenges.AnalysisBase.Sobolev.SobolevInequalitiesC1"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $n$ be a natural number and let
$$
1\le p < n,\qquad p^*=\frac{np}{n-p},\qquad p\le q\le p^*.
$$
There is a real constant $C>0$, depending only on $n,p,q$, such that every
continuously differentiable function $u:\mathbb R^n\to\mathbb R$ with compact
topological support satisfies
$$
\|u\|_{L^q(\mathbb R^n)}
\le C\bigl(\|u\|_{L^p(\mathbb R^n)}+\|Du\|_{L^p(\mathbb R^n)}\bigr).
$$
Here topological support means $\overline{\{x:u(x)\ne0\}}$, all norms use Lebesgue
measure, and $Du(x)$ is the Fréchet derivative with its operator norm for the
Euclidean norm on $\mathbb R^n$, equal to the Euclidean norm of the gradient.

## Why it matters

This fills the range between the original integrability exponent and the
critical exponent on the whole space, where finite-measure exponent inclusion
is unavailable. It is the classical compactly supported form of the continuous
Sobolev embedding at intermediate exponents.

## Proof idea

Choose $0\le\theta\le1$ with $1/q=(1-\theta)/p+\theta/p^*$. Apply
[[Lyapunov-Inequality]] and bound the interpolated product by
$\|u\|_{L^p}+\|u\|_{L^{p^*}}$. Then apply
[[Gagliardo-Nirenberg-Sobolev-C1]] to the second term and enlarge the constant
to absorb the first. This also includes $q=p$ and $q=p^*$.

## Fidelity

Brezis (2011), Corollary 9.10, printed p. 281, gives the continuous embedding
$W^{1,p}(\mathbb R^n)\subseteq L^q(\mathbb R^n)$ for $1\le p<n$ and
$p\le q\le p^*$. This declaration restricts it to globally $C^1$ real-valued
functions with compact support; it does not cover all Sobolev equivalence
classes. Brezis's Sobolev norm on printed p. 263 is
$\|u\|_{L^p}+\sum_{i=1}^n\|\partial_i u\|_{L^p}$, with an equivalent
$p$-sum norm also allowed. The formal bound instead uses
$\|u\|_{L^p}+\|Du\|_{L^p}$ with the Euclidean operator norm inside the latter
$L^p$ norm. These norms are equivalent in finite dimension, and the change is
absorbed in the unspecified constant.

The formal norms are extended nonnegative `eLpNorm` values. The assumptions
force $n\ge2$ and finite positive $p,q,p^*$, and compact support and continuous
differentiability make all norms finite. The derivative is the genuine Fréchet
derivative, measured in the Euclidean operator norm, which is the gradient's
Euclidean norm. The denominator $n-p$ is positive. There are no project-defined
predicates in the signature, and no extra integrability hypotheses are assumed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.SobolevInequalitiesC1`

**Lean:** `AnalysisBase.Sobolev.sobolev_interpolated_c1`, in `AnalysisBase.Sobolev.SobolevInequalitiesC1`

```lean
AnalysisBase.Sobolev.sobolev_interpolated_c1 {n : ℕ} {p q : ENNReal} (hp : 1 ≤ p) (hpn : p < ↑n)
  (hpq : p ≤ q) (hq_le : q ≤ ↑n * p / (↑n - p)) :
  ∃ C,
    0 < C ∧
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
        ContDiff ℝ 1 u →
          HasCompactSupport u →
            MeasureTheory.eLpNorm u q MeasureTheory.volume ≤
              ENNReal.ofReal C *
                (MeasureTheory.eLpNorm u p MeasureTheory.volume +
                  MeasureTheory.eLpNorm (fderiv ℝ u) p MeasureTheory.volume)
```

**Proof record:** [[Sobolev-Interpolated-C1.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
