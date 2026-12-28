---
type: "theorem"
title: "Weak limit of regularized weak variational inequalities with a separate test set"
summary: "A weakly convergent sequence in a closed convex set solving regularized weak variational inequalities against a separate test set has its limit in the closed convex set and solves the limiting weak inequality on that test set."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.weak_vi_on_testSet_of_regularized_weak_vi"]
challenge: "Challenges.AnalysisBase.Monotone.VanishingRegularization"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its continuous dual, let $K \subseteq X$ be convex and closed, let $D \subseteq X$, and let $A, B : X \to X'$ be maps. Let $(\varepsilon_n)_{n \in \mathbb{N}}$ be a sequence in $\mathbb{R}$ converging to $0$, let $(u_n)_{n \in \mathbb{N}}$ be a sequence in $X$ with $u_n \in K$ for all $n \in \mathbb{N}$, and let $u_0 \in X$ satisfy $f(u_n) \to f(u_0)$ as $n \to \infty$ for every $f \in X'$. If for every $n \in \mathbb{N}$ and every $v \in D$,
$$
\langle (A + \varepsilon_n B) v,\, v - u_n \rangle \ge 0,
$$
then $u_0 \in K$ and for every $v \in D$,
$$
\langle A v,\, v - u_0 \rangle \ge 0.
$$

## Why it matters

In PDE and mean-field game applications, approximate solutions lie in a closed convex solution space $K$ while weak variational inequalities are first tested only against a smoother dense or restricted test class $D$; this lemma records both $u_0 \in K$ and the limiting inequality on $D$.

## Proof idea

By [[Mazur-Tail]], $u_0$ is a norm limit of convex combinations of tails of $(u_n)$, which lie in $K$ by convexity and whose limit lies in $K$ by closedness; the variational inequality on $D$ follows from [[Weak-VI-Of-Regularized-Weak-VI]].

## Fidelity

This result is standard and new to this project with no single source. In Lean, $K$ and $D$ are completely independent subsets of $X$ ($D$ need not be contained in $K$ or satisfy any convexity or topological condition), completeness of $X$ is not needed for weak closedness of $K$, and neither monotonicity of $A, B$ nor a sign condition on $\varepsilon_n$ is assumed.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.VanishingRegularization`

**Lean:** `AnalysisBase.Monotone.weak_vi_on_testSet_of_regularized_weak_vi`, in `AnalysisBase.Monotone.VanishingRegularization`

```lean
AnalysisBase.Monotone.weak_vi_on_testSet_of_regularized_weak_vi.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [NormedSpace ℝ X] {K D : Set X} (hK : Convex ℝ K) (hK_closed : IsClosed K)
  {A B : X → StrongDual ℝ X} {ε : ℕ → ℝ} (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) {u : ℕ → X}
  (hu : ∀ (n : ℕ), u n ∈ K) {u₀ : X}
  (hweak : ∀ (f : StrongDual ℝ X), Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f u₀)))
  (hvi : ∀ (n : ℕ), ∀ v ∈ D, 0 ≤ ((A + ε n • B) v) (v - u n)) : u₀ ∈ K ∧ ∀ v ∈ D, 0 ≤ (A v) (v - u₀)
```

**Proof record:** [[Weak-VI-On-TestSet-Of-Regularized-Weak-VI.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
