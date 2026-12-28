---
type: "theorem"
title: "Weak limit of regularized weak variational inequalities with operators eventually constant at each test"
summary: "If weakly convergent elements of a closed convex set solve weak variational inequalities for A_n + ε_n B with ε_n → 0, and A_n v is eventually equal to L at a test v, then the limit lies in the set and L(v − u₀) ≥ 0."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.weak_vi_on_testSet_of_eventually_eq"]
challenge: "Challenges.AnalysisBase.Monotone.EventuallyConstantRegularization"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its continuous dual, let $K \subseteq X$ be convex and closed, let $D \subseteq X$, let $A_n : X \to X'$ for $n \in \mathbb{N}$ and $B : X \to X'$ be maps, and let $(\varepsilon_n)_{n \in \mathbb{N}}$ be a sequence in $\mathbb{R}$ converging to $0$. Let $(u_n)_{n \in \mathbb{N}}$ be a sequence in $X$ with $u_n \in K$ for all $n$, and let $u_0 \in X$ satisfy $f(u_n) \to f(u_0)$ as $n \to \infty$ for every $f \in X'$. If for every $n \in \mathbb{N}$ and every $v \in D$,
$$
\langle (A_n + \varepsilon_n B) v,\, v - u_n \rangle \ge 0,
$$
then $u_0 \in K$, and for every $v \in D$ and every $L \in X'$ such that $A_n v = L$ for all sufficiently large $n$,
$$
\langle L,\, v - u_0 \rangle \ge 0.
$$

## Why it matters

In the weak power-growth theorem of Ferreira, Gomes and Üçer the operator $A_n$ is built from a Hamiltonian regularized by infimal convolution, which changes with $n$ and does not converge in any operator norm. At a bounded test, however, the regularized Hamiltonian equals the original one once $n$ is large, so $A_n v$ is eventually constant. This lemma passes to the limit in that situation, where [[Weak-VI-On-TestSet-Of-Regularized-Weak-VI]] needs one fixed operator.

## Proof idea

Membership $u_0 \in K$ is the first part of [[Weak-VI-On-TestSet-Of-Regularized-Weak-VI]]. For the inequality, for large $n$ the left side is $\langle L, v - u_n\rangle + \varepsilon_n \langle Bv, v - u_n\rangle$. The first term tends to $\langle L, v - u_0\rangle$ by weak convergence, and the second tends to $0$ because $\langle Bv, v - u_n\rangle$ converges and $\varepsilon_n \to 0$. A limit of eventually nonnegative numbers is nonnegative.

## Fidelity

This result is standard and new to this project with no single source. It is the step of the paper's proof of the weak power-growth theorem (Ferreira–Gomes–Üçer 2025, lines 1963–1986 of the revised source) in which the regularized operators are replaced, at a fixed bounded test, by their eventual common value. In Lean, $D$ need not be contained in $K$, and neither monotonicity of $A_n$, $B$ nor a sign condition on $\varepsilon_n$ is assumed.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.EventuallyConstantRegularization`

**Lean:** `AnalysisBase.Monotone.weak_vi_on_testSet_of_eventually_eq`, in `AnalysisBase.Monotone.EventuallyConstantRegularization`

```lean
AnalysisBase.Monotone.weak_vi_on_testSet_of_eventually_eq.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [NormedSpace ℝ X] {K D : Set X} (hK : Convex ℝ K) (hK_closed : IsClosed K)
  {A : ℕ → X → StrongDual ℝ X} {B : X → StrongDual ℝ X} {ε : ℕ → ℝ}
  (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) {u : ℕ → X} (hu : ∀ (n : ℕ), u n ∈ K) {u₀ : X}
  (hweak : ∀ (f : StrongDual ℝ X), Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f u₀)))
  (hvi : ∀ (n : ℕ), ∀ v ∈ D, 0 ≤ ((A n + ε n • B) v) (v - u n)) :
  u₀ ∈ K ∧ ∀ v ∈ D, ∀ (L : StrongDual ℝ X), (∀ᶠ (n : ℕ) in Filter.atTop, A n v = L) → 0 ≤ L (v - u₀)
```

**Proof record:** [[Weak-VI-On-TestSet-Of-Eventually-Eq.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
