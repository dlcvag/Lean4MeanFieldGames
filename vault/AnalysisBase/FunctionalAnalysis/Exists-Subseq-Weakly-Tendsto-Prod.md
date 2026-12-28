---
type: "theorem"
title: "Common weakly convergent subsequence in a product of reflexive spaces"
summary: "Every bounded sequence in the product of two reflexive real normed spaces admits a single subsequence along which both coordinates converge weakly."
tags: ["analysis", "functional-analysis", "project-lemma"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_prod"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.WeakProduct"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $X$ and $Y$ be real normed spaces whose canonical inclusions into their continuous double duals $X''$ and $Y''$ are surjective, let $X'$ and $Y'$ be their continuous duals, and let $(u_n)_{n \in \mathbb{N}}$ be a sequence in $X \times Y$, written componentwise as $u_n = (u_{n,1}, u_{n,2})$, whose range $\{u_n : n \in \mathbb{N}\}$ is bounded in $X \times Y$. Then there exist $x \in X$, $y \in Y$, and a strictly increasing map $\varphi : \mathbb{N} \to \mathbb{N}$ such that $f_X(u_{\varphi(n), 1}) \to f_X(x)$ for every $f_X \in X'$ and $f_Y(u_{\varphi(n), 2}) \to f_Y(y)$ for every $f_Y \in Y'$ as $n \to \infty$.

## Why it matters

In coupled PDE and mean-field game approximations, one needs a single common subsequence index $\varphi$ along which both components (such as density and value function) converge weakly at the same time.

## Proof idea

By [[Reflexive-Product]], $X \times Y$ is reflexive, so [[Eberlein-Smulian-Sequential]] extracts a weakly convergent subsequence $u_{\varphi(n)} \rightharpoonup z$ in $X \times Y$; [[Weakly-Tendsto-Prod-Iff]] splits this into weak convergence of the two coordinates to $z_1$ and $z_2$.

## Fidelity

This result is standard and new to this project with no single source. Reflexivity of $X$ and $Y$ is stated via surjectivity of `NormedSpace.inclusionInDoubleDual` with no explicit `[CompleteSpace]` binders, boundedness of the sequence is `Bornology.IsBounded (Set.range u)` with respect to the product $\sup$-norm, and weak convergence is written pointwise against `StrongDual ℝ X` and `StrongDual ℝ Y`.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.WeakProduct`

**Lean:** `AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_prod`, in `AnalysisBase.FunctionalAnalysis.WeakProduct`

```lean
AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_prod.{u_1, u_2} {X : Type u_1}
  {Y : Type u_2} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (hX : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ X))
  (hY : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ Y)) {u : ℕ → X × Y}
  (hu : Bornology.IsBounded (Set.range u)) :
  ∃ x y φ,
    StrictMono φ ∧
      (∀ (fx : StrongDual ℝ X),
          Filter.Tendsto (fun n => fx (u (φ n)).1) Filter.atTop (nhds (fx x))) ∧
        ∀ (fy : StrongDual ℝ Y), Filter.Tendsto (fun n => fy (u (φ n)).2) Filter.atTop (nhds (fy y))
```

**Proof record:** [[Exists-Subseq-Weakly-Tendsto-Prod.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
