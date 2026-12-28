---
type: "theorem"
title: "Square-root bound by the logarithmic monotonicity"
summary: "For a, b > 0, 4(sqrt a - sqrt b)^2 is at most (a - b)(log a - log b)."
tags: ["analysis", "convexity", "inequalities", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.four_mul_sq_sqrt_sub_le"]
challenge: "Challenges.AnalysisBase.Convex.LogInequalities"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

For all real numbers $a,b>0$,
$$4\,(\sqrt a-\sqrt b)^2\le (a-b)(\log a-\log b).$$

## Why it matters

It compares the Fisher information $|\nabla\sqrt m|^2$ with the monotonicity of the logarithm, which is how entropy and Fisher-information estimates are closed in mean field games with a logarithmic coupling.

## Proof idea

By symmetry take $a\ge b$ and put $t=\sqrt{a/b}\ge1$. The inequality $2(t-1)/(t+1)\le\log t$ (proved by the mean value theorem, its difference having nonnegative derivative) gives $4(t-1)^2\le (t^2-1)\,2\log t$. Multiply by $b$.

## Fidelity

No hypothesis beyond positivity is needed, and the statement is symmetric in $a$ and $b$. There is no division by zero or junk value: `Real.sqrt` and `Real.log` are applied to positive reals only. A project lemma; the Lean proof is adapted from the author's formalization of a weak-strong uniqueness paper.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.LogInequalities`

**Lean:** `AnalysisBase.Convex.four_mul_sq_sqrt_sub_le`, in `AnalysisBase.Convex.LogInequalities`

```lean
AnalysisBase.Convex.four_mul_sq_sqrt_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
  4 * (√a - √b) ^ 2 ≤ (a - b) * (Real.log a - Real.log b)
```

**Proof record:** [[Four-Sq-Sqrt-Sub-Le-Log.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
