---
type: "theorem"
title: "Weak limit of regularized weak variational inequalities"
summary: "A weak limit of solutions of regularized weak variational inequalities solves the unregularized weak variational inequality as the regularization parameter tends to zero."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.weak_vi_of_regularized_weak_vi"]
challenge: "Challenges.AnalysisBase.Monotone.VanishingRegularization"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its continuous dual, let $D \subseteq X$, and let $A, B : X \to X'$ be maps. Let $(\varepsilon_n)_{n \in \mathbb{N}}$ be a sequence in $\mathbb{R}$ converging to $0$, let $(u_n)_{n \in \mathbb{N}}$ be a sequence in $X$, and let $u_0 \in X$ satisfy $f(u_n) \to f(u_0)$ as $n \to \infty$ for every $f \in X'$. If for every $n \in \mathbb{N}$ and every $v \in D$,
$$
\langle (A + \varepsilon_n B) v,\, v - u_n \rangle \ge 0,
$$
then for every $v \in D$,
$$
\langle A v,\, v - u_0 \rangle \ge 0.
$$

## Why it matters

It isolates the pure passage-to-the-limit step in Minty's weak formulation: because $A$ and $B$ are evaluated only at fixed test vectors $v \in D$, weak convergence of $u_n$ suffices to pass to the limit and drop the $\varepsilon_n B v$ perturbation.

## Proof idea

Fix $v \in D$. Since $A v, B v \in X'$, weak convergence gives $\langle A v, v - u_n \rangle \to \langle A v, v - u_0 \rangle$ and $\langle B v, v - u_n \rangle \to \langle B v, v - u_0 \rangle$; multiplying the bounded convergent sequence $\langle B v, v - u_n \rangle$ by $\varepsilon_n \to 0$ sends the perturbation term to $0$, and closedness of $[0, \infty)$ preserves nonnegativity in the limit.

## Fidelity

This result is standard and new to this project with no single source. Neither monotonicity nor continuity of $A$ or $B$ is assumed, no sign condition is imposed on $\varepsilon_n$, and neither $u_n$ nor $u_0$ is required to lie in $D$. Sequences are indexed by $\mathbb{N}$ starting at $0$, and weak convergence is expressed directly via testing against every `f : StrongDual ℝ X` rather than through a weak-space topology.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.VanishingRegularization`

**Lean:** `AnalysisBase.Monotone.weak_vi_of_regularized_weak_vi`, in `AnalysisBase.Monotone.VanishingRegularization`

```lean
AnalysisBase.Monotone.weak_vi_of_regularized_weak_vi.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {D : Set X} {A B : X → StrongDual ℝ X} {ε : ℕ → ℝ}
  (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) {u : ℕ → X} {u₀ : X}
  (hweak : ∀ (f : StrongDual ℝ X), Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f u₀)))
  (hvi : ∀ (n : ℕ), ∀ v ∈ D, 0 ≤ ((A + ε n • B) v) (v - u n)) (v : X) : v ∈ D → 0 ≤ (A v) (v - u₀)
```

**Proof record:** [[Weak-VI-Of-Regularized-Weak-VI.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
