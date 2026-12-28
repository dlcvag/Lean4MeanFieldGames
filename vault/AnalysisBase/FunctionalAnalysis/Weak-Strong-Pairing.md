---
type: "theorem"
title: "Pairing a weak limit with a strong limit"
summary: "A weakly convergent sequence paired with norm-convergent functionals converges to the paired limits."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.tendsto_apply_of_weakly_tendsto_of_tendsto"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.WeakConvergence"
task: "WEAK-STRONG-PAIRING"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

If $u_n \rightharpoonup x$ in $E$ and $f_n \to f$ in the norm of $E^*$, then $f_n(u_n) \to f(x)$.

Here $E$ is a real normed space, $u_n \rightharpoonup x$ means $f(u_n) \to f(x)$ for every continuous linear functional $f$ on $E$, and $f_n \overset{*}{\rightharpoonup} f$ means $f_n(x) \to f(x)$ for every $x \in E$.

## Why it matters

Weak and weak-* limits are how every existence proof in the project passes to the limit: in the monotone variational inequalities behind the stationary and time-dependent papers, approximate solutions converge only weakly, and these facts are what let the nonlinear terms pass to the limit.

## Fidelity

Brezis (2011), Proposition 3.5(iv), printed p. 58, for a Banach space $E$. Completeness isn't used: the proof writes $f_n(u_n) - f(x) = (f_n - f)(u_n) + f(u_n) - f(x)$ and uses boundedness of $(u_n)$, which holds in any normed space by [[Weak-Limit-Bounded]]. Section 14 of `plan.md` allows the normed setting.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.WeakConvergence`

**Lean:** `AnalysisBase.FunctionalAnalysis.tendsto_apply_of_weakly_tendsto_of_tendsto`, in `AnalysisBase.FunctionalAnalysis.WeakConvergence`

```lean
AnalysisBase.FunctionalAnalysis.tendsto_apply_of_weakly_tendsto_of_tendsto.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℕ → E} {x : E}
  (hweak : ∀ (f : StrongDual ℝ E), Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f x)))
  {f : ℕ → StrongDual ℝ E} {f₀ : StrongDual ℝ E} (hf : Filter.Tendsto f Filter.atTop (nhds f₀)) :
  Filter.Tendsto (fun n => (f n) (u n)) Filter.atTop (nhds (f₀ x))
```

**Proof record:** [[Weak-Strong-Pairing.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
