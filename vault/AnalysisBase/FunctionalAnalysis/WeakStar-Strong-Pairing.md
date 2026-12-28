---
type: "theorem"
title: "Pairing a weak-* limit with a strong limit"
summary: "Weak-* convergent functionals evaluated along a norm-convergent sequence converge to the paired limits."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.tendsto_apply_of_weakStar_tendsto_of_tendsto"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.WeakConvergence"
task: "WEAKSTAR-STRONG-PAIRING"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

If $E$ is a Banach space, $f_n \overset{*}{\rightharpoonup} f$ in $E^*$ and $u_n \to x$ in $E$, then $f_n(u_n) \to f(x)$.

Here $E$ is a real normed space, $u_n \rightharpoonup x$ means $f(u_n) \to f(x)$ for every continuous linear functional $f$ on $E$, and $f_n \overset{*}{\rightharpoonup} f$ means $f_n(x) \to f(x)$ for every $x \in E$.

## Why it matters

Weak and weak-* limits are how every existence proof in the project passes to the limit: in the monotone variational inequalities behind the stationary and time-dependent papers, approximate solutions converge only weakly, and these facts are what let the nonlinear terms pass to the limit.

## Fidelity

Brezis (2011), Proposition 3.13(iv), printed p. 63, for a Banach space $E$, as here.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.WeakConvergence`

**Lean:** `AnalysisBase.FunctionalAnalysis.tendsto_apply_of_weakStar_tendsto_of_tendsto`, in `AnalysisBase.FunctionalAnalysis.WeakConvergence`

```lean
AnalysisBase.FunctionalAnalysis.tendsto_apply_of_weakStar_tendsto_of_tendsto.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℕ → StrongDual ℝ E}
  {f₀ : StrongDual ℝ E}
  (hweak : ∀ (x : E), Filter.Tendsto (fun n => (f n) x) Filter.atTop (nhds (f₀ x))) {u : ℕ → E}
  {x : E} (hu : Filter.Tendsto u Filter.atTop (nhds x)) :
  Filter.Tendsto (fun n => (f n) (u n)) Filter.atTop (nhds (f₀ x))
```

**Proof record:** [[WeakStar-Strong-Pairing.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
