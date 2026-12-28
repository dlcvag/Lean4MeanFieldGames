---
type: "theorem"
title: "Mazur's Lemma via Convex Combinations"
summary: "If a sequence in a real normed space converges weakly to x, then some sequence of convex combinations of its terms converges strongly to x."
tags: ["analysis", "functional-analysis", "weak-topology", "convex"]
aliases: ["Brezis Corollary 3.8", "Mazur's Lemma"]
lean: ["AnalysisBase.FunctionalAnalysis.exists_tendsto_convexHull_of_weakly_tendsto"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.MazurComplements"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real normed space, and let $(u_n)_{n \in \mathbb{N}}$ be a sequence in $E$ converging weakly to $x \in E$, meaning that $f(u_n) \to f(x)$ as $n \to \infty$ for every continuous linear functional $f \in E'$. Then there exists a sequence $(y_n)_{n \in \mathbb{N}}$ in the convex hull $\operatorname{conv}\{u_k \mid k \in \mathbb{N}\}$ such that $y_n \to x$ strongly (in norm) as $n \to \infty$.

## Why it matters

Mazur's lemma upgrades weak convergence to strong convergence of convex combinations, which is crucial for passing to the limit in convex functionals and differential inclusions.

## Proof idea

Weak convergence places $x$ in the weak closure of $\operatorname{conv}\{u_k \mid k \in \mathbb{N}\}$. Since norm-closed and weakly closed convex hulls coincide in any real normed space (`toWeakSpace_closedConvexHull_eq`), $x$ lies in the norm closure of $\operatorname{conv}\{u_k \mid k \in \mathbb{N}\}$, yielding a strongly convergent sequence in the convex hull.

## Fidelity

This is Brezis (2011), Corollary 3.8 (Mazur), printed p. 61. Completeness of $E$ is not needed and is omitted. Weak convergence is stated via continuous linear functionals `∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))`. Vacuity check: holds for any weakly convergent sequence in any real normed space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.MazurComplements`

**Lean:** `AnalysisBase.FunctionalAnalysis.exists_tendsto_convexHull_of_weakly_tendsto`, in `AnalysisBase.FunctionalAnalysis.MazurComplements`

```lean
AnalysisBase.FunctionalAnalysis.exists_tendsto_convexHull_of_weakly_tendsto.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℕ → E} {x : E}
  (hweak : ∀ (f : StrongDual ℝ E), Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f x))) :
  ∃ y, (∀ (n : ℕ), y n ∈ (convexHull ℝ) (Set.range u)) ∧ Filter.Tendsto y Filter.atTop (nhds x)
```

**Proof record:** [[Mazur-Convex-Combinations.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
