---
type: "theorem"
title: "Mazur's lemma with initial segments"
summary: "A weak limit is a strong limit of convex combinations of the first terms of the sequence."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.exists_tendsto_convexHull_initial_of_weakly_tendsto"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.WeakClosure"
task: "MAZUR-INITIAL"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

If $u_n \rightharpoonup x$ in $E$, there are $z_n \in \operatorname{conv}\{u_0, \dots, u_n\}$ with $z_n \to x$ in norm.

Here $E$ is a real normed space, $u_n \rightharpoonup x$ means $f(u_n) \to f(x)$ for every continuous linear functional $f$ on $E$, and $f_n \overset{*}{\rightharpoonup} f$ means $f_n(x) \to f(x)$ for every $x \in E$.

## Why it matters

Weak and weak-* limits are how every existence proof in the project passes to the limit: in the monotone variational inequalities behind the stationary and time-dependent papers, approximate solutions converge only weakly, and these facts are what let the nonlinear terms pass to the limit.

## Fidelity

Brezis (2011), Exercise 3.4, question 2, printed p. 80, for a Banach space $E$, with the sequence indexed from $1$ rather than $0$. As for [[Mazur-Tail]], completeness isn't needed, and section 14 of `plan.md` allows the normed setting.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.WeakClosure`

**Lean:** `AnalysisBase.FunctionalAnalysis.exists_tendsto_convexHull_initial_of_weakly_tendsto`, in `AnalysisBase.FunctionalAnalysis.WeakClosure`

```lean
AnalysisBase.FunctionalAnalysis.exists_tendsto_convexHull_initial_of_weakly_tendsto.{u_1}
  {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℕ → E} {x : E}
  (hweak : ∀ (f : StrongDual ℝ E), Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f x))) :
  ∃ z, (∀ (n : ℕ), z n ∈ (convexHull ℝ) (u '' Set.Iic n)) ∧ Filter.Tendsto z Filter.atTop (nhds x)
```

**Proof record:** [[Mazur-Initial.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
