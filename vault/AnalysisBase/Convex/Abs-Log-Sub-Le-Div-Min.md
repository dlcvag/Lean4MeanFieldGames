---
type: "theorem"
title: "Lipschitz bound for the logarithm in terms of the smaller argument"
summary: "For a, b > 0, |log a - log b| is at most |a - b| divided by min(a, b)."
tags: ["analysis", "convexity", "inequalities", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.abs_log_sub_le_div_min"]
challenge: "Challenges.AnalysisBase.Convex.LogInequalities"
task: "LOG-SQRT-INEQUALITIES"
sources: []
authored_by: ["claude"]
---

## Statement

For all real numbers $a,b>0$,
$$|\log a-\log b|\le \frac{|a-b|}{\min(a,b)}.$$

## Why it matters

It is the quantitative Lipschitz estimate of $\log$ on $[m,\infty)$, used to control logarithmic couplings of densities that are bounded below by $m>0$. It is a companion of [[Four-Sq-Sqrt-Sub-Le-Log]].

## Proof idea

By symmetry take $a\ge b$. Then $\log a-\log b=\log(a/b)\le a/b-1=(a-b)/b$, since $\log x\le x-1$.

## Fidelity

Both arguments are positive, so no junk value of $\log$ or of the division enters; $\min(a,b)>0$. A project lemma; the Lean proof is adapted from the author's formalization of a weak-strong uniqueness paper.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.LogInequalities`

**Lean:** `AnalysisBase.Convex.abs_log_sub_le_div_min`, in `AnalysisBase.Convex.LogInequalities`

```lean
AnalysisBase.Convex.abs_log_sub_le_div_min {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
  |Real.log a - Real.log b| ≤ |a - b| / min a b
```

**Proof record:** [[Abs-Log-Sub-Le-Div-Min.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
