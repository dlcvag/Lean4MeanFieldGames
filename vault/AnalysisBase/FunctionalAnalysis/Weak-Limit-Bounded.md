---
type: "theorem"
title: "Weakly convergent sequences are bounded"
summary: "A weakly convergent sequence in a normed space is bounded."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.isBounded_range_of_weakly_tendsto"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.WeakConvergence"
task: "WEAK-LIMIT-BOUNDED"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

If $u_n \rightharpoonup x$ in $E$, then $(u_n)$ is bounded.

Here $E$ is a real normed space, $u_n \rightharpoonup x$ means $f(u_n) \to f(x)$ for every continuous linear functional $f$ on $E$, and $f_n \overset{*}{\rightharpoonup} f$ means $f_n(x) \to f(x)$ for every $x \in E$.

## Why it matters

Weak and weak-* limits are how every existence proof in the project passes to the limit: in the monotone variational inequalities behind the stationary and time-dependent papers, approximate solutions converge only weakly, and these facts are what let the nonlinear terms pass to the limit.

## Fidelity

Brezis (2011), Proposition 3.5(iii), printed p. 58, states this for a Banach space $E$, the standing assumption of his Chapter 3. Completeness isn't needed: the proof applies the uniform boundedness principle to the images of $u_n$ in the bidual, which act on the dual $E^*$, and $E^*$ is complete for any normed space. Section 14 of `plan.md` allows the general normed setting, and an auditor should check this argument. Weak convergence is written through its definition, Brezis, Proposition 3.5(i), rather than Mathlib's `WeakSpace` topology, so the statement stays readable.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.WeakConvergence`

**Lean:** `AnalysisBase.FunctionalAnalysis.isBounded_range_of_weakly_tendsto`, in `AnalysisBase.FunctionalAnalysis.WeakConvergence`

```lean
AnalysisBase.FunctionalAnalysis.isBounded_range_of_weakly_tendsto.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℕ → E} {x : E}
  (hweak : ∀ (f : StrongDual ℝ E), Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f x))) :
  Bornology.IsBounded (Set.range u)
```

**Proof record:** [[Weak-Limit-Bounded.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
