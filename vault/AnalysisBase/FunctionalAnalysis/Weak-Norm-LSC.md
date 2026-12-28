---
type: "theorem"
title: "The norm is weakly lower semicontinuous"
summary: "The norm of a weak limit is at most the lower limit of the norms."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.norm_le_liminf_of_weakly_tendsto"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.WeakConvergence"
task: "WEAK-NORM-LSC"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

If $u_n \rightharpoonup x$ in $E$, then $\Vert x\Vert \le \liminf_n \Vert u_n\Vert$.

Here $E$ is a real normed space, $u_n \rightharpoonup x$ means $f(u_n) \to f(x)$ for every continuous linear functional $f$ on $E$, and $f_n \overset{*}{\rightharpoonup} f$ means $f_n(x) \to f(x)$ for every $x \in E$.

## Why it matters

Weak and weak-* limits are how every existence proof in the project passes to the limit: in the monotone variational inequalities behind the stationary and time-dependent papers, approximate solutions converge only weakly, and these facts are what let the nonlinear terms pass to the limit.

## Fidelity

Brezis (2011), Proposition 3.5(iii), printed p. 58, for a Banach space $E$. As for boundedness, completeness isn't used: the bound follows from $|f(x)| = \lim |f(u_n)| \le \Vert f\Vert \liminf \Vert u_n\Vert$ and the Hahn–Banach formula $\Vert x\Vert = \sup_{\Vert f\Vert \le 1} |f(x)|$, valid in any normed space. Section 14 of `plan.md` allows the normed setting. The lower limit is Lean's `liminf` of a real sequence, which is meaningful here because the sequence is bounded, by [[Weak-Limit-Bounded]], and nonnegative.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.WeakConvergence`

**Lean:** `AnalysisBase.FunctionalAnalysis.norm_le_liminf_of_weakly_tendsto`, in `AnalysisBase.FunctionalAnalysis.WeakConvergence`

```lean
AnalysisBase.FunctionalAnalysis.norm_le_liminf_of_weakly_tendsto.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℕ → E} {x : E}
  (hweak : ∀ (f : StrongDual ℝ E), Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f x))) :
  ‖x‖ ≤ Filter.liminf (fun n => ‖u n‖) Filter.atTop
```

**Proof record:** [[Weak-Norm-LSC.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
