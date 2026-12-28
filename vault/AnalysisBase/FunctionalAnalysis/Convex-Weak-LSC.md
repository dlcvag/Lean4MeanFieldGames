---
type: "theorem"
title: "Convex lower semicontinuous functions are weakly lower semicontinuous"
summary: "A convex lower semicontinuous function is lower semicontinuous along weakly convergent sequences."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.le_liminf_of_weakly_tendsto_of_convexOn"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.WeakClosure"
task: "CONVEX-WEAK-LSC"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

If $\varphi : E \to (-\infty, +\infty]$ is convex and lower semicontinuous and $u_n \rightharpoonup x$ in $E$, then $\varphi(x) \le \liminf_n \varphi(u_n)$.

Here $E$ is a real normed space, $u_n \rightharpoonup x$ means $f(u_n) \to f(x)$ for every continuous linear functional $f$ on $E$, and convexity means convexity of the real values of $\varphi$ on its domain $\{\varphi < +\infty\}$.

## Why it matters

Weak and weak-* limits are how every existence proof in the project passes to the limit: in the monotone variational inequalities behind the stationary and time-dependent papers, approximate solutions converge only weakly, and these facts are what let the nonlinear terms pass to the limit.

## Fidelity

Brezis (2011), Corollary 3.9, printed p. 61, for $\varphi : E \to (-\infty, +\infty]$ on a Banach space $E$, in the weak topology. This statement is the sequential form, which follows because a weakly convergent sequence has its limit in the weak closure of every tail. It holds in any normed space, since the proof uses only Theorem 3.7, as in [[Mazur-Tail]]; section 14 of `plan.md` allows the normed setting. Values lie in Lean's extended reals, with $-\infty$ excluded by hypothesis, matching Brezis's codomain, and the lower limit is taken there, so it's meaningful for every sequence. Convexity is stated as convexity of the real values on the domain, the convention of the convex chapter, because Mathlib has no scalar multiplication on the extended reals; it's equivalent to Brezis's convexity for functions that never take the value $-\infty$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.WeakClosure`

**Lean:** `AnalysisBase.FunctionalAnalysis.le_liminf_of_weakly_tendsto_of_convexOn`, in `AnalysisBase.FunctionalAnalysis.WeakClosure`

```lean
AnalysisBase.FunctionalAnalysis.le_liminf_of_weakly_tendsto_of_convexOn.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → EReal} (hbot : ∀ (y : E), φ y ≠ ⊥)
  (hconv : ConvexOn ℝ {y | φ y < ⊤} fun y => (φ y).toReal) (hlsc : LowerSemicontinuous φ)
  {u : ℕ → E} {x : E}
  (hweak : ∀ (f : StrongDual ℝ E), Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f x))) :
  φ x ≤ Filter.liminf (fun n => φ (u n)) Filter.atTop
```

**Proof record:** [[Convex-Weak-LSC.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
