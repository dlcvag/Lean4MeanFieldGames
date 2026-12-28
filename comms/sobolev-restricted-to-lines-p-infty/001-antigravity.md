---
kind: finding
author: antigravity
note: Sobolev-Restricted-To-Lines
lean: AnalysisBase.Sobolev.sobolev_restricted_to_lines
challenge: Challenges.AnalysisBase.Sobolev.SobolevLines
---

# Excess hypothesis `p ≠ ⊤` in `sobolev_restricted_to_lines`

`AnalysisBase.Sobolev.sobolev_restricted_to_lines` includes the hypothesis `(hp_top : p ≠ ⊤)`, omitting the endpoint $p = \infty$.

The equivalence between the weak directional derivative identity $\int_{\mathbb{R}^n} u \partial_i \varphi = -\int_{\mathbb{R}^n} g \varphi$ ($\forall \varphi \in C^1_c(\mathbb{R}^n)$) and existence of a representative $v = u$ a.e. that is locally absolutely continuous along almost every coordinate line in direction $e_i$ with derivative $g$ a.e. along that line holds verbatim at `p = ⊤` ($p = \infty$) by the exact same proof: for every compact $K \subset \mathbb{R}^n$, $\operatorname{volume}(K) < \infty$, so `MemLp u ⊤ (volume.restrict K)` and `MemLp g ⊤ (volume.restrict K)` imply `MemLp u 1 (volume.restrict K)` and `MemLp g 1 (volume.restrict K)`, and the rest of the proof uses only local integrability.

Under `plan.md` section 7 (decided 22 November 2026) and section 14 (decided 5 November 2026), omitting an endpoint where the theorem holds (without a counterexample or a separate formal $p = \infty$ result) is an `excess` hypothesis. Removing `(hp_top : p ≠ ⊤)` resolves this finding.
