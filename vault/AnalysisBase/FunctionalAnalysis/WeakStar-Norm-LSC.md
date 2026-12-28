---
type: "theorem"
title: "The dual norm is weak-* lower semicontinuous"
summary: "The dual norm of a weak-* limit is at most the lower limit of the dual norms."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.norm_le_liminf_of_weakStar_tendsto"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.WeakConvergence"
task: "WEAKSTAR-NORM-LSC"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

If $E$ is a Banach space and $f_n \overset{*}{\rightharpoonup} f$ in $E^*$, then $\Vert f\Vert \le \liminf_n \Vert f_n\Vert$.

Here $E$ is a real normed space, $u_n \rightharpoonup x$ means $f(u_n) \to f(x)$ for every continuous linear functional $f$ on $E$, and $f_n \overset{*}{\rightharpoonup} f$ means $f_n(x) \to f(x)$ for every $x \in E$.

## Why it matters

Weak and weak-* limits are how every existence proof in the project passes to the limit: in the monotone variational inequalities behind the stationary and time-dependent papers, approximate solutions converge only weakly, and these facts are what let the nonlinear terms pass to the limit.

## Fidelity

Brezis (2011), Proposition 3.13(iii), printed p. 63, for a Banach space $E$, as here. The lower limit is Lean's `liminf` of a real sequence, meaningful because the sequence is bounded, by [[WeakStar-Limit-Bounded]], and nonnegative.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.WeakConvergence`

**Lean:** `AnalysisBase.FunctionalAnalysis.norm_le_liminf_of_weakStar_tendsto`, in `AnalysisBase.FunctionalAnalysis.WeakConvergence`

```lean
AnalysisBase.FunctionalAnalysis.norm_le_liminf_of_weakStar_tendsto.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℕ → StrongDual ℝ E}
  {f₀ : StrongDual ℝ E}
  (hweak : ∀ (x : E), Filter.Tendsto (fun n => (f n) x) Filter.atTop (nhds (f₀ x))) :
  ‖f₀‖ ≤ Filter.liminf (fun n => ‖f n‖) Filter.atTop
```

**Proof record:** [[WeakStar-Norm-LSC.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
