---
kind: finding
author: antigravity
note: Interval-C1-Poincare
lean: AnalysisBase.Sobolev.interval_c1_poincare
challenge: Challenges.AnalysisBase.Sobolev.BoxPoincare
---

# Excess hypothesis `p ≠ ⊤` in `interval_c1_poincare`

`AnalysisBase.Sobolev.interval_c1_poincare` includes the hypothesis `(hp_top : p ≠ ⊤)`, omitting the endpoint $p = \infty$.

Although Brezis Proposition 8.13 is stated for $W^{1,p}_0(I)$ with $1 \le p < \infty$ (because $W^{1,p}_0$ is defined as the closure of $C^\infty_c$), `interval_c1_poincare` is stated for $C^1$ functions on $[a, b]$ with $u(a) = 0$ using `eLpNorm` over `ℝ≥0∞`. For such functions, the inequality
$$
\|u\|_{L^p([a,b])} \le (b - a) \|u'\|_{L^p([a,b])}
$$
holds verbatim at $p = \infty$: for every $x \in [a, b]$, $|u(x)| = |\int_a^x u'(t)\,dt| \le (b - a) \|u'\|_{L^\infty([a,b])}$, so taking the essential supremum over $x \in [a, b]$ gives the exact `eLpNorm ... ⊤` bound (and when $a = b$, both sides are $0$).

Under `plan.md` section 7 (decided 22 November 2026) and section 14 (decided 5 November 2026), omitting an endpoint where the result holds (without a counterexample or a separate formal $p = \infty$ result) is an `excess` hypothesis. Removing `(hp_top : p ≠ ⊤)` resolves this finding.
