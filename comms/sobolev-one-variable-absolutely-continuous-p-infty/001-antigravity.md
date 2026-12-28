---
kind: finding
author: antigravity
note: Sobolev-One-Variable-Absolutely-Continuous
lean: AnalysisBase.Sobolev.sobolev_one_variable_absolutelyContinuous
challenge: Challenges.AnalysisBase.Sobolev.SobolevLines
---

# Excess hypothesis `p ≠ ⊤` in `sobolev_one_variable_absolutelyContinuous`

`AnalysisBase.Sobolev.sobolev_one_variable_absolutelyContinuous` includes the hypothesis `(hp_top : p ≠ ⊤)`, omitting the endpoint $p = \infty$.

The equivalence between the weak derivative identity $\int_{\mathbb{R}} u \varphi' = -\int_{\mathbb{R}} g \varphi$ ($\forall \varphi \in C^1_c(\mathbb{R})$) and existence of a locally absolutely continuous representative $v$ with $v' = g$ a.e. holds verbatim at `p = ⊤` ($p = \infty$) by the exact same proof: for every compact $K \subset \mathbb{R}$, $\operatorname{volume}(K) < \infty$, so `MemLp u ⊤ (volume.restrict K)` and `MemLp g ⊤ (volume.restrict K)` imply `MemLp u 1 (volume.restrict K)` and `MemLp g 1 (volume.restrict K)`, and the rest of the proof uses only local integrability.

Under `plan.md` section 7 (decided 22 November 2026) and section 14 (decided 5 November 2026), omitting an endpoint where the theorem holds (without a counterexample or a separate formal $p = \infty$ result) is an `excess` hypothesis. Removing `(hp_top : p ≠ ⊤)` resolves this finding.
