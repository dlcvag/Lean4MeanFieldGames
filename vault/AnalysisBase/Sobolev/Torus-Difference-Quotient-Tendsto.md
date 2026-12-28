---
type: "theorem"
title: "Strong convergence of torus difference quotients"
summary: "For finite exponents including one, coordinate difference quotients converge in Lp to the torus weak derivative."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_differenceQuotient_tendsto"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusDifferenceQuotients"
sources: ["evansPartialDifferentialEquations2010", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$, including $d=0$, and let $1\le p<\infty$. Use the normalized Haar
measure $\mu_d$ on $\mathbb T^d$ and the quotient map $q:\mathbb R^d\to\mathbb T^d$
from [[Torus-Measure]]. For $u$ in the [[Torus-Sobolev-Space]] $W^{1,p}(\mathbb T^d)$,
write $f=\operatorname{value}(u)$ and $g_i=\partial_i u$ for its real $L^p$ value and
coordinate weak derivatives. For every $i\in\{1,\ldots,d\}$, with $e_i$ the $i$th
Euclidean coordinate vector,
$$
\lim_{\substack{h\to0\\h\ne0}}
\left\|\frac{f(\cdot+q(h e_i))-f}{h}-g_i\right\|_{L^p(\mu_d)}=0.
$$
Thus the limit is strong $L^p$ convergence along nonzero real steps from either side
of zero. When $d=0$ there is no coordinate to which this assertion applies.

## Why it matters

Weak derivatives can be approximated strongly by finite differences, including at
$p=1$. This permits passage from translation identities to derivative identities
in estimates for periodic equations.

## Proof idea

For a smooth periodic function, Taylor's formula and bounded second derivatives give
a uniform error of order $|h|$. For general $u$, use smooth periodic approximation in
the Sobolev graph norm. The uniform difference-quotient estimate bounds the quotient
of the approximation error independently of nonzero $h$, and the gradient projection
also controls its derivative. Splitting the error into these two terms and the smooth
Taylor error proves convergence.

## Fidelity

The source ingredients are Evans, *Partial Differential Equations*, second edition,
§5.8.2, Theorem 3(i), printed p. 292 (uniform difference-quotient control), and §5.3.2,
Theorem 2, printed p. 265 (smooth approximation), together with Brezis, *Functional
Analysis, Sobolev Spaces and Partial Differential Equations*, Theorem 9.2, printed
p. 265. Strong convergence here is a consequence of those estimates and approximation
arguments, not a verbatim restatement of any of these numbered results.

The books work on Euclidean domains. Evans's approximation theorem assumes a bounded
open domain and gives approximation in the full Sobolev norm. Brezis's theorem gives
global approximation of the value and local approximation of the gradient on an
arbitrary open domain, with global gradient approximation on all of Euclidean space.
Here periodic smooth functions approximate both value and gradient globally on the
unit torus. The local difference-quotient estimates are likewise adapted to global
translations with normalized Haar measure and no boundary cutoff. The exponent range
is $1\le p<\infty$, including $p=1$; no reflexive-space
argument is needed for this convergence result, and no $p=\infty$ convergence is asserted.
The Sobolev space stores the value and weak derivative classes together with an
equivalent maximum graph norm.

Lean states convergence to zero of the extended $L^p$ seminorm of the representative
error. For every nonzero step that error is in $L^p$, so this is precisely the displayed
norm convergence and is independent of representative choices. The punctured
neighborhood filter explicitly excludes $h=0$, where Lean totalizes division to zero.
The limit is over real steps, not just a selected sequence. Dimension zero is admitted,
but its coordinate type is empty.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusDifferenceQuotients`

**Lean:** `AnalysisBase.Sobolev.torus_differenceQuotient_tendsto`, in `AnalysisBase.Sobolev.TorusDifferenceQuotients`

```lean
AnalysisBase.Sobolev.torus_differenceQuotient_tendsto {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (hp_top : p ≠ ⊤) (u : ↥(AnalysisBase.Sobolev.Torus.W1p d p)) (i : Fin d) :
  Filter.Tendsto
    (fun h =>
      MeasureTheory.eLpNorm
        (fun x =>
          (↑↑(AnalysisBase.Sobolev.Torus.value u)
                  (x + AnalysisBase.Domains.torusQuotient d (h • EuclideanSpace.single i 1)) -
                ↑↑(AnalysisBase.Sobolev.Torus.value u) x) /
              h -
            ↑↑((AnalysisBase.Sobolev.Torus.gradient i) u) x)
        p (AnalysisBase.Domains.torusMeasure d))
    (nhdsWithin 0 {0}ᶜ) (nhds 0)
```

**Proof record:** [[Torus-Difference-Quotient-Tendsto.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
