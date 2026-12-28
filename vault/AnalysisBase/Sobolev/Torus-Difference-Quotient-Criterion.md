---
type: "theorem"
title: "Difference-quotient criterion for the torus Sobolev space"
summary: "Uniform coordinate translation bounds give torus Sobolev membership and the same bound on each weak partial derivative."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_differenceQuotient_criterion"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusDifferenceQuotients"
sources: ["evansPartialDifferentialEquations2010", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$, including $d=0$, and let $1 < p \le \infty$. Equip
$\mathbb T^d=(\mathbb R/\mathbb Z)^d$ with normalized Haar measure $\mu_d$, and let
$q:\mathbb R^d\to\mathbb T^d$ be the quotient map, as in [[Torus-Measure]].
Let $u\in L^p(\mathbb T^d,\mu_d;\mathbb R)$ and $C\in\mathbb R$ with $C\ge0$.
Suppose that for every coordinate $i\in\{1,\ldots,d\}$ and every $h\in\mathbb R$,
$$
\bigl\|u(\cdot+q(h e_i))-u\bigr\|_{L^p(\mu_d)}\le C|h|,
$$
where $e_i$ is the $i$th Euclidean coordinate vector. Then there exists
$v\in W^{1,p}(\mathbb T^d)$, the [[Torus-Sobolev-Space]], such that
$$
\operatorname{value}(v)=u,
\qquad
\|\partial_i v\|_{L^p(\mu_d)}\le C
\quad\text{for every }i\in\{1,\ldots,d\}.
$$
Here the value and coordinate weak-derivative maps are those of that Sobolev space,
and equality of values is equality of $L^p$ classes.

## Why it matters

Translation estimates can establish Sobolev regularity without constructing derivatives
in advance. This criterion supplies the reverse implication in
[[Torus-Sobolev-Iff-Translation-Lipschitz]] and retains a quantitative bound on each
derivative.

## Proof idea

For each coordinate, take the steps $h_n=1/(n+1)$. The hypothesis bounds the corresponding
difference quotients by $C$ in $L^p$. For $1<p<\infty$, weak sequential compactness gives
a weakly convergent subsequence whose limit has norm at most $C$. At $p=\infty$,
[[Linfty-Weak-Star-Compactness]] gives a weak-* convergent subsequence with the same
essential bound. Smooth periodic tests are integrable, so they can be used in the
weak-* pairing with $L^1$. In both cases, move the translation onto the test function
using Haar invariance and pass to the limit in the test function's difference quotient.
This identifies the limit as the coordinate weak derivative. Assemble these derivative
classes and $u$ into the weak-gradient graph.

## Fidelity

The criterion, including $p=\infty$, adapts Brezis (2011), *Functional Analysis, Sobolev
Spaces and Partial Differential Equations*, Proposition 9.3, (iii) implying (i) via (ii),
printed pp. 267–268, to the torus. His testing argument from (iii) to (ii) uses coordinate
translations. The step from (ii) to (i) uses the dual representation in Proposition 8.3,
printed p. 206, with $L^\infty=(L^1)^*$ at the endpoint.

Evans (2010), *Partial Differential Equations*, second edition, §5.8.2, Theorem 3(ii),
printed pp. 292–293, covers $1<p<\infty$ and supplies the compactness argument followed
in Lean. The Lean endpoint proof uses the same argument with weak-* sequential
compactness, as in Brezis §4.3, part C(ii), printed pp. 101–102.

The sources use open Euclidean domains with Lebesgue measure. Here the torus has Haar
probability measure, and all coordinate translations act globally through $q$. The
hypothesis uses one common $C$ for all coordinates and real steps. For nonzero steps this
is a difference-quotient bound, and at zero it reads $0\le0$. Evans assumes a bound on the
vector of difference quotients and concludes a bound on the vector gradient. The formal
bound $C$ applies separately to each coordinate in the hypothesis and the conclusion.

Lean uses native real $L^p$ classes and the Sobolev weak-gradient graph, so the conclusion
is existence of a graph element with prescribed value. Its exponent lies in $[0,\infty]$,
with assumptions imposing $1<p\le\infty$. The translation bound is written with the
extended $L^p$ seminorm and the nonnegative embedding of $C|h|$. Since translations
preserve Haar measure and $u\in L^p$, this is the displayed ordinary
$L^p$ norm inequality. The explicit $C\ge0$ agrees with that embedding. Dimension zero
is included: there are no coordinate hypotheses or derivative bounds, and every value
belongs to the graph with empty gradient. These empty coordinate quantifiers are the
intended zero-dimensional case.

The widened statement awaits independent audit.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusDifferenceQuotients`

**Lean:** `AnalysisBase.Sobolev.torus_differenceQuotient_criterion`, in `AnalysisBase.Sobolev.TorusDifferenceQuotients`

```lean
AnalysisBase.Sobolev.torus_differenceQuotient_criterion {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (hp : 1 < p) (u : ↥(MeasureTheory.Lp ℝ p (AnalysisBase.Domains.torusMeasure d))) {C : ℝ}
  (hC : 0 ≤ C)
  (hu :
    ∀ (i : Fin d) (h : ℝ),
      MeasureTheory.eLpNorm
          (fun x =>
            ↑↑u (x + AnalysisBase.Domains.torusQuotient d (h • EuclideanSpace.single i 1)) - ↑↑u x)
          p (AnalysisBase.Domains.torusMeasure d) ≤
        ENNReal.ofReal (C * |h|)) :
  ∃ v,
    AnalysisBase.Sobolev.Torus.value v = u ∧
      ∀ (i : Fin d), ‖(AnalysisBase.Sobolev.Torus.gradient i) v‖ ≤ C
```

**Proof record:** [[Torus-Difference-Quotient-Criterion.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
