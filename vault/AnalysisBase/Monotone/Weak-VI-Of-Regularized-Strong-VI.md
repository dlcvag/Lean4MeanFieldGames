---
type: "theorem"
title: "Weak limit of regularized strong variational inequalities"
summary: "A weak limit of solutions in a set to nonnegative monotone regularizations of a strong variational inequality solves the unregularized weak variational inequality."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.weak_vi_of_regularized_strong_vi"]
challenge: "Challenges.AnalysisBase.Monotone.VanishingRegularization"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its continuous dual, let $K \subseteq X$, and let $A, B : X \to X'$ be [[Monotone-Operator|monotone]] on $K$. Let $(\varepsilon_n)_{n \in \mathbb{N}}$ be a sequence in $\mathbb{R}$ with $\varepsilon_n \ge 0$ for all $n \in \mathbb{N}$ and $\varepsilon_n \to 0$ as $n \to \infty$, let $(u_n)_{n \in \mathbb{N}}$ be a sequence in $X$ with $u_n \in K$ for all $n \in \mathbb{N}$, and let $u_0 \in X$ satisfy $f(u_n) \to f(u_0)$ as $n \to \infty$ for every $f \in X'$. If for every $n \in \mathbb{N}$ and every $v \in K$,
$$
\langle (A + \varepsilon_n B) u_n,\, v - u_n \rangle \ge 0,
$$
then for every $v \in K$,
$$
\langle A v,\, v - u_0 \rangle \ge 0.
$$

## Why it matters

Regularized problems typically produce strong solutions $u_n \in K$ for $A + \varepsilon_n B$, where the operator is evaluated at the varying point $u_n$; converting each regularized inequality to the weak form allows passage to the weak limit without strong convergence of $u_n$.

## Proof idea

For each $n$, $A + \varepsilon_n B$ is monotone on $K$ by [[IsMonotoneOperator-Add-Smul]], so [[Weak-VI-Of-Strong-VI]] turns the strong inequality at $u_n \in K$ into the weak inequality $\langle (A + \varepsilon_n B) v, v - u_n \rangle \ge 0$ for all $v \in K$; [[Weak-VI-Of-Regularized-Weak-VI]] then passes to the limit as $n \to \infty$.

## Fidelity

This result is standard and new to this project with no single source. Notice that $K$ is neither assumed convex nor closed here, and accordingly the conclusion does not state $u_0 \in K$—only the weak inequality against test points $v \in K$. Nonnegativity $\varepsilon_n \ge 0$ (including $\varepsilon_n = 0$) suffices.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.VanishingRegularization`

**Lean:** `AnalysisBase.Monotone.weak_vi_of_regularized_strong_vi`, in `AnalysisBase.Monotone.VanishingRegularization`

```lean
AnalysisBase.Monotone.weak_vi_of_regularized_strong_vi.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {K : Set X} {A B : X → StrongDual ℝ X}
  (hA : AnalysisBase.Monotone.IsMonotoneOperator K A)
  (hB : AnalysisBase.Monotone.IsMonotoneOperator K B) {ε : ℕ → ℝ} (hε_nonneg : ∀ (n : ℕ), 0 ≤ ε n)
  (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) {u : ℕ → X} (hu : ∀ (n : ℕ), u n ∈ K) {u₀ : X}
  (hweak : ∀ (f : StrongDual ℝ X), Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f u₀)))
  (hvi : ∀ (n : ℕ), ∀ v ∈ K, 0 ≤ ((A + ε n • B) (u n)) (v - u n)) (v : X) :
  v ∈ K → 0 ≤ (A v) (v - u₀)
```

**Proof record:** [[Weak-VI-Of-Regularized-Strong-VI.proof]]

## Lean dependencies

- [[Monotone-Operator]]
<!-- generated:end -->
