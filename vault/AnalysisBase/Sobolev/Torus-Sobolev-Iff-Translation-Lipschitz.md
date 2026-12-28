---
type: "theorem"
title: "Torus Sobolev membership and Lipschitz translation bounds"
summary: "For 1 < p ≤ ∞, a torus Lp class has weak derivatives in Lp exactly when its translations satisfy a Lipschitz bound."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_sobolev_iff_translation_lipschitz"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusDifferenceQuotients"
sources: ["brezisFunctionalAnalysisSobolev2010", "evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$, including $d=0$, and let $1 < p \le \infty$. Equip $\mathbb T^d$ with
normalized Haar measure $\mu_d$, and let $q:\mathbb R^d\to\mathbb T^d$ be the quotient
map, as in [[Torus-Measure]]. For $u\in L^p(\mathbb T^d,\mu_d;\mathbb R)$,
$$
\begin{aligned}
&\exists v\in W^{1,p}(\mathbb T^d),\quad \operatorname{value}(v)=u\\
&\qquad\Longleftrightarrow\\
&\exists C\in\mathbb R,\quad C\ge0\quad\text{and}\quad
  \forall h\in\mathbb R^d,\quad
  \bigl\|u(\cdot+q(h))-u\bigr\|_{L^p(\mu_d)}\le C\|h\|_2.
\end{aligned}
$$
Here $W^{1,p}(\mathbb T^d)$ and its value map are the [[Torus-Sobolev-Space]], equality
of values is equality of $L^p$ classes, and $\|h\|_2$ is the Euclidean norm. The single
constant $C$ must work for every translation vector $h$.

## Why it matters

This characterizes first-order periodic Sobolev regularity using only the translation
action on $L^p$. It is useful when estimates are available for translated solutions
before their weak derivatives have been identified.

## Proof idea

For $1<p<\infty$, smooth periodic approximation and integration along segments give
the translation estimate. At $p=\infty$, apply the existing translation bound from
the Lipschitz representative of a periodic Sobolev function. Both cases allow
$C=d\sum_{i=1}^d\|\partial_i v\|_{L^p}$. Conversely, substitute $h=t e_i$ into the
assumed bound and use $\|t e_i\|_2=|t|$. The [[Torus-Difference-Quotient-Criterion]]
then supplies a Sobolev element whose value is $u$.

## Fidelity

This is a periodic adaptation of Brezis (2011), *Functional Analysis, Sobolev Spaces and
Partial Differential Equations*, Proposition 9.3, (i) equivalent to (iii), printed
pp. 267–268, with the same exponent range $1<p\le\infty$. Evans (2010), *Partial
Differential Equations*, second edition, §5.8.2, Theorem 3(i)–(ii), printed pp. 292–293,
gives a finite-exponent comparison in terms of vector difference quotients. Part (i)
covers $1\le p<\infty$, and part (ii) requires $1<p<\infty$.

At $p=\infty$, Brezis derives the translation bound by passing to the limit in the
finite-exponent estimates. For Sobolev membership he uses the dual representation
step in Proposition 8.3, printed p. 206. Lean's reverse implication uses the periodic
criterion, which extends Evans's subsequence argument by taking a weak-* limit against
$L^1$ tests as in Brezis §4.3, part C(ii), printed pp. 101–102.

Brezis states the criterion on an open Euclidean domain, with translations on interior
subdomains and steps restricted by distance to the boundary. Proposition 9.3 also gives
a global translation bound on all of $\mathbb R^d$. Here the domain is the compact
periodic torus with Haar probability measure, and every $h\in\mathbb R^d$ acts globally
through its quotient class. The right-hand side uses the Euclidean length of the specified
translation vector.

The formal conclusion expresses Sobolev membership through existence of an element
of the weak-gradient graph with value equal to the given native real $L^p$ class.
The bound is written using the extended $L^p$ seminorm on representatives and the
nonnegative embedding of $C\|h\|_2$. Since translates of $u$ are in $L^p$ and $C\ge0$,
this agrees with the displayed ordinary norm inequality. The statement asserts only
existence of a common constant, with no optimal-constant or gradient-norm formula.
Dimension zero is included: the only translation is the identity and the weak-gradient
graph has an empty gradient tuple with no derivative conditions, so both sides hold
with $C=0$.

The widened statement awaits independent audit.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusDifferenceQuotients`

**Lean:** `AnalysisBase.Sobolev.torus_sobolev_iff_translation_lipschitz`, in `AnalysisBase.Sobolev.TorusDifferenceQuotients`

```lean
AnalysisBase.Sobolev.torus_sobolev_iff_translation_lipschitz {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (hp : 1 < p) (u : ↥(MeasureTheory.Lp ℝ p (AnalysisBase.Domains.torusMeasure d))) :
  (∃ v, AnalysisBase.Sobolev.Torus.value v = u) ↔
    ∃ C,
      0 ≤ C ∧
        ∀ (h : EuclideanSpace ℝ (Fin d)),
          MeasureTheory.eLpNorm (fun x => ↑↑u (x + AnalysisBase.Domains.torusQuotient d h) - ↑↑u x)
              p (AnalysisBase.Domains.torusMeasure d) ≤
            ENNReal.ofReal (C * ‖h‖)
```

**Proof record:** [[Torus-Sobolev-Iff-Translation-Lipschitz.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
