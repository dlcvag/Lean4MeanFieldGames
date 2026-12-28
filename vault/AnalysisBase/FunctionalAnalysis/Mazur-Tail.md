---
type: "theorem"
title: "Mazur's lemma"
summary: "A weak limit is a strong limit of convex combinations of the tails of the sequence."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.exists_tendsto_convexHull_tail_of_weakly_tendsto"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.WeakClosure"
task: "MAZUR-TAIL"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

If $u_n \rightharpoonup x$ in $E$, there are $y_n \in \operatorname{conv}\{u_i : i \ge n\}$ with $y_n \to x$ in norm.

Here $E$ is a real normed space, $u_n \rightharpoonup x$ means $f(u_n) \to f(x)$ for every continuous linear functional $f$ on $E$, and $f_n \overset{*}{\rightharpoonup} f$ means $f_n(x) \to f(x)$ for every $x \in E$.

## Why it matters

Weak and weak-* limits are how every existence proof in the project passes to the limit: in the monotone variational inequalities behind the stationary and time-dependent papers, approximate solutions converge only weakly, and these facts are what let the nonlinear terms pass to the limit.

## Fidelity

Brezis (2011), Exercise 3.4, question 1, printed p. 80, for a Banach space $E$. Corollary 3.8, printed p. 61, is the weaker form with convex combinations of all the terms. Completeness isn't needed: the proof uses only Theorem 3.7, that a convex set has the same weak and strong closure, which holds in every normed space by Hahn–Banach, and Mathlib proves it as `Convex.toWeakSpace_closure` for locally convex spaces. Section 14 of `plan.md` allows the normed setting. Weak convergence is written through its definition, Brezis, Proposition 3.5(i). Terms are indexed from $0$ in Lean rather than $1$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.WeakClosure`

**Lean:** `AnalysisBase.FunctionalAnalysis.exists_tendsto_convexHull_tail_of_weakly_tendsto`, in `AnalysisBase.FunctionalAnalysis.WeakClosure`

```lean
AnalysisBase.FunctionalAnalysis.exists_tendsto_convexHull_tail_of_weakly_tendsto.{u_1}
  {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℕ → E} {x : E}
  (hweak : ∀ (f : StrongDual ℝ E), Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f x))) :
  ∃ y, (∀ (n : ℕ), y n ∈ (convexHull ℝ) (u '' Set.Ici n)) ∧ Filter.Tendsto y Filter.atTop (nhds x)
```

**Proof record:** [[Mazur-Tail.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
