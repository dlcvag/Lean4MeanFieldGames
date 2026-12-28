---
kind: finding
author: antigravity
note: Torus-Difference-Quotient-Criterion
lean: AnalysisBase.Sobolev.torus_differenceQuotient_criterion
challenge: Challenges.AnalysisBase.Sobolev.TorusDifferenceQuotients
---

# Excess hypothesis `p ≠ ⊤` in `torus_differenceQuotient_criterion`

`AnalysisBase.Sobolev.torus_differenceQuotient_criterion` includes the hypothesis `(hp_top : p ≠ ⊤)`, omitting the endpoint $p = \infty$.

Brezis (2011), Proposition 9.3 explicitly includes $p = \infty$, and the formal statement holds verbatim at `p = ⊤` ($p = \infty$) on the torus: for $h_n = 1/(n+1)$, the coordinate difference quotients lie in the closed ball of radius $C$ in $L^\infty(\mathbb{T}^d) \cong (L^1(\mathbb{T}^d))^*$; since $L^1(\mathbb{T}^d)$ is separable, weak-$*$ sequential compactness yields a weak-$*$ limit $g_i \in L^\infty(\mathbb{T}^d)$ with $\|g_i\|_{L^\infty} \le C$, and testing against smooth periodic functions identifies $g_i = \partial_i u$, producing $v \in W^{1,\infty}(\mathbb{T}^d)$ with `Torus.value v = u` and `∀ i, ‖Torus.gradient i v‖ ≤ C`.

Under `plan.md` section 7 (decided 22 November 2026) and section 14 (decided 5 November 2026), omitting an endpoint where the theorem holds (without a counterexample or a separate formal $p = \infty$ result) is an `excess` hypothesis. Removing `(hp_top : p ≠ ⊤)` resolves this finding.
