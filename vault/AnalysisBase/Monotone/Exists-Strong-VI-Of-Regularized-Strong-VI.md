---
type: "theorem"
title: "Existence of a strong variational inequality solution from bounded regularized strong solutions"
summary: "In a reflexive space, if the target operator is monotone and hemicontinuous on a closed convex set, a uniformly norm-bounded sequence of regularized strong solutions admits a weakly convergent subsequence whose limit solves the strong variational inequality."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.exists_strong_vi_of_regularized_strong_vi"]
challenge: "Challenges.AnalysisBase.Monotone.VanishingRegularization"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $X$ be a real normed space whose canonical inclusion into its continuous double dual $X''$ is surjective, let $X'$ be its continuous dual, let $K \subseteq X$ be convex and closed, let $A : X \to X'$ be [[Monotone-Operator|monotone]] and [[Hemicontinuous-Operator|hemicontinuous]] on $K$, and let $B : X \to X'$ be monotone on $K$. Let $(\varepsilon_n)_{n \in \mathbb{N}}$ be a sequence in $\mathbb{R}$ with $\varepsilon_n > 0$ for all $n \in \mathbb{N}$ and $\varepsilon_n \to 0$ as $n \to \infty$, let $(u_n)_{n \in \mathbb{N}}$ be a sequence in $X$ with $u_n \in K$ for all $n \in \mathbb{N}$, and let $C \in \mathbb{R}$ satisfy $\Vert u_n \Vert \le C$ for all $n \in \mathbb{N}$. Suppose that for every $n \in \mathbb{N}$ and every $v \in K$,
$$
\langle (A + \varepsilon_n B) u_n,\, v - u_n \rangle \ge 0.
$$
Then there exist $u_0 \in K$ and a strictly increasing map $\varphi : \mathbb{N} \to \mathbb{N}$ such that $f(u_{\varphi(n)}) \to f(u_0)$ as $n \to \infty$ for every $f \in X'$, and
$$
\langle A u_0,\, v - u_0 \rangle \ge 0 \qquad \text{for all } v \in K.
$$

## Why it matters

It completes the abstract vanishing-regularization scheme for strong variational inequalities when $A$ is monotone and hemicontinuous on $K$ without being coercive on $K$: approximate regularized solutions together with a uniform norm bound yield a strong solution for $A$.

## Proof idea

Apply [[Exists-Weak-VI-Of-Regularized-Strong-VI]] to extract $u_0 \in K$ and $\varphi$ solving the weak variational inequality on $K$, and then upgrade $u_0$ to a strong solution using [[Minty-Lemma]].

## Fidelity

This result is standard and new to this project with no single source. Only $A$ is assumed hemicontinuous on $K$: neither hemicontinuity nor coercivity of $B$ appears in the hypotheses because the regularized solutions $u_n$ and their uniform bound $\Vert u_n \Vert \le C$ are taken as inputs. As in [[Exists-Weak-VI-Of-Regularized-Strong-VI]], reflexivity is stated via `NormedSpace.inclusionInDoubleDual ℝ X` without `[CompleteSpace X]`, and strict positivity $0 < \varepsilon_n$ is assumed.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.VanishingRegularization`

**Lean:** `AnalysisBase.Monotone.exists_strong_vi_of_regularized_strong_vi`, in `AnalysisBase.Monotone.VanishingRegularization`

```lean
AnalysisBase.Monotone.exists_strong_vi_of_regularized_strong_vi.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  (hX : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ X)) {K : Set X} (hK : Convex ℝ K)
  (hK_closed : IsClosed K) {A B : X → StrongDual ℝ X}
  (hA : AnalysisBase.Monotone.IsMonotoneOperator K A)
  (hB : AnalysisBase.Monotone.IsMonotoneOperator K B)
  (hA_hemi : AnalysisBase.Monotone.IsHemicontinuousOperator K A) {ε : ℕ → ℝ}
  (hε_pos : ∀ (n : ℕ), 0 < ε n) (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) {u : ℕ → X}
  (hu : ∀ (n : ℕ), u n ∈ K) (hvi : ∀ (n : ℕ), ∀ v ∈ K, 0 ≤ ((A + ε n • B) (u n)) (v - u n)) {C : ℝ}
  (hbound : ∀ (n : ℕ), ‖u n‖ ≤ C) :
  ∃ u₀ φ,
    u₀ ∈ K ∧
      StrictMono φ ∧
        (∀ (f : StrongDual ℝ X), Filter.Tendsto (fun n => f (u (φ n))) Filter.atTop (nhds (f u₀))) ∧
          ∀ v ∈ K, 0 ≤ (A u₀) (v - u₀)
```

**Proof record:** [[Exists-Strong-VI-Of-Regularized-Strong-VI.proof]]

## Lean dependencies

- [[Hemicontinuous-Operator]]
- [[Monotone-Operator]]
<!-- generated:end -->
