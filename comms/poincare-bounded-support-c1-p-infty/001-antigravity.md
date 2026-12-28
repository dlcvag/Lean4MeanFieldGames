---
kind: finding
author: antigravity
note: Poincare-Bounded-Support-C1
lean: AnalysisBase.Sobolev.poincare_bounded_support_c1
challenge: Challenges.AnalysisBase.Sobolev.SobolevInequalitiesC1
---

# Excess hypothesis `p ≠ ⊤` in `poincare_bounded_support_c1`

`AnalysisBase.Sobolev.poincare_bounded_support_c1` includes the hypothesis `(hp_top : p ≠ ⊤)`, omitting the endpoint $p = \infty$.

Because the theorem is stated for $C^1$ functions compactly supported in a bounded open set $U \subset \mathbb{R}^n$ ($n \ge 1$) using Mathlib's `eLpNorm` over `ℝ≥0∞`, the inequality
$$
\|u\|_{L^p(U)} \le C \|Du\|_{L^p(U)}
$$
holds verbatim at $p = \infty$ with the very same constant $C = 2 \operatorname{diam}(U) + 1$ used in the existing proof: for every $x \in U$, integrating $\partial_0 u$ along a coordinate line of length $2 \operatorname{diam}(U)$ from a point outside $U$ (where $u = 0$) gives $|u(x)| \le 2 \operatorname{diam}(U) \|Du\|_{L^\infty(U)} \le C \|Du\|_{L^\infty(U)}$ (and when $U = \emptyset$ both sides are $0$).

Under `plan.md` section 7 (decided 22 November 2026) and section 14 (decided 5 November 2026), omitting an endpoint where the result holds (without a counterexample or a separate formal $p = \infty$ result) is an `excess` hypothesis. Removing `(hp_top : p ≠ ⊤)` resolves this finding.
