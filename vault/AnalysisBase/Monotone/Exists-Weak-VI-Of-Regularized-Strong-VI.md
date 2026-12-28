---
type: "theorem"
title: "Existence of a weak variational inequality solution from bounded regularized strong solutions"
summary: "In a reflexive space, a uniformly norm-bounded sequence of regularized strong variational inequality solutions on a closed convex set admits a weakly convergent subsequence whose limit solves the weak variational inequality."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.exists_weak_vi_of_regularized_strong_vi"]
challenge: "Challenges.AnalysisBase.Monotone.VanishingRegularization"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $X$ be a real normed space whose canonical inclusion into its continuous double dual $X''$ is surjective, let $X'$ be its continuous dual, let $K \subseteq X$ be convex and closed, and let $A, B : X \to X'$ be [[Monotone-Operator|monotone]] on $K$. Let $(\varepsilon_n)_{n \in \mathbb{N}}$ be a sequence in $\mathbb{R}$ with $\varepsilon_n > 0$ for all $n \in \mathbb{N}$ and $\varepsilon_n \to 0$ as $n \to \infty$, let $(u_n)_{n \in \mathbb{N}}$ be a sequence in $X$ with $u_n \in K$ for all $n \in \mathbb{N}$, and let $C \in \mathbb{R}$ satisfy $\Vert u_n \Vert \le C$ for all $n \in \mathbb{N}$. Suppose that for every $n \in \mathbb{N}$ and every $v \in K$,
$$
\langle (A + \varepsilon_n B) u_n,\, v - u_n \rangle \ge 0.
$$
Then there exist $u_0 \in K$ and a strictly increasing map $\varphi : \mathbb{N} \to \mathbb{N}$ such that $f(u_{\varphi(n)}) \to f(u_0)$ as $n \to \infty$ for every $f \in X'$, and
$$
\langle A v,\, v - u_0 \rangle \ge 0 \qquad \text{for all } v \in K.
$$

## Why it matters

It packages weak sequential compactness with the vanishing-regularization limit: once an a priori norm bound $\Vert u_n \Vert \le C$ is established for regularized solutions in a reflexive space, a weak variational inequality solution in $K$ follows immediately.

## Proof idea

The uniform bound $\Vert u_n \Vert \le C$ implies boundedness of the range of $(u_n)$, so [[Eberlein-Smulian-Sequential]] extracts a strictly increasing subsequence $\varphi$ and a weak limit $u_0 \in X$. Convexity and closedness of $K$ give $u_0 \in K$ via [[Mazur-Tail]], and [[Weak-VI-Of-Regularized-Strong-VI]] applied along $\varphi$ yields the weak variational inequality for $A$.

## Fidelity

This result is standard and new to this project with no single source. Reflexivity of $X$ is formalized as `Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)` with no explicit `[CompleteSpace X]` instance, and weak convergence is written via testing against every `f : StrongDual ℝ X`. Note that the Lean theorem assumes strict positivity $0 < \varepsilon_n$ (matching standard regularization sequences, although $0 \le \varepsilon_n$ would suffice in the proof).

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.VanishingRegularization`

**Lean:** `AnalysisBase.Monotone.exists_weak_vi_of_regularized_strong_vi`, in `AnalysisBase.Monotone.VanishingRegularization`

```lean
AnalysisBase.Monotone.exists_weak_vi_of_regularized_strong_vi.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  (hX : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ X)) {K : Set X} (hK : Convex ℝ K)
  (hK_closed : IsClosed K) {A B : X → StrongDual ℝ X}
  (hA : AnalysisBase.Monotone.IsMonotoneOperator K A)
  (hB : AnalysisBase.Monotone.IsMonotoneOperator K B) {ε : ℕ → ℝ} (hε_pos : ∀ (n : ℕ), 0 < ε n)
  (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) {u : ℕ → X} (hu : ∀ (n : ℕ), u n ∈ K)
  (hvi : ∀ (n : ℕ), ∀ v ∈ K, 0 ≤ ((A + ε n • B) (u n)) (v - u n)) {C : ℝ}
  (hbound : ∀ (n : ℕ), ‖u n‖ ≤ C) :
  ∃ u₀ φ,
    u₀ ∈ K ∧
      StrictMono φ ∧
        (∀ (f : StrongDual ℝ X), Filter.Tendsto (fun n => f (u (φ n))) Filter.atTop (nhds (f u₀))) ∧
          ∀ v ∈ K, 0 ≤ (A v) (v - u₀)
```

**Proof record:** [[Exists-Weak-VI-Of-Regularized-Strong-VI.proof]]

## Lean dependencies

- [[Monotone-Operator]]
<!-- generated:end -->
