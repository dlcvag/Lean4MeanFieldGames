---
type: "theorem"
title: "Componentwise characterization of weak convergence in a binary product"
summary: "A sequence in the product of two real normed spaces converges weakly if and only if each coordinate sequence converges weakly."
tags: ["analysis", "functional-analysis", "project-lemma"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.weakly_tendsto_prod_iff"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.WeakProduct"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $X$ and $Y$ be real normed spaces with continuous duals $X'$ and $Y'$, let $(u_n)_{n \in \mathbb{N}}$ be a sequence in $X \times Y$ written componentwise as $u_n = (u_{n,1}, u_{n,2})$, and let $z = (z_1, z_2) \in X \times Y$. Then $f(u_n) \to f(z)$ as $n \to \infty$ for every continuous linear functional $f \in (X \times Y)'$ if and only if both $f_X(u_{n,1}) \to f_X(z_1)$ for every $f_X \in X'$ and $f_Y(u_{n,2}) \to f_Y(z_2)$ for every $f_Y \in Y'$.

## Why it matters

Coupled variational inequalities and mean-field game systems evolve pairs $(m_n, u_n)$ in product spaces; this equivalence translates weak convergence in the product space into separate weak convergence of each component.

## Proof idea

Composing $f_X \in X'$ and $f_Y \in Y'$ with the continuous projections $X \times Y \to X$ and $X \times Y \to Y$ gives coordinate weak convergence from product weak convergence. Conversely, every $f \in (X \times Y)'$ decomposes as $f(p_1, p_2) = (f \circ \iota_1)(p_1) + (f \circ \iota_2)(p_2)$ via the continuous coordinate inclusions $\iota_1, \iota_2$.

## Fidelity

This result is standard and new to this project with no single source. In Lean, $X \times Y$ carries Mathlib's product $\sup$-norm (`Prod.normedAddCommGroup`), weak convergence is expressed directly by testing against `StrongDual ℝ`, completeness of $X$ or $Y$ is not assumed, and sequences are indexed by $\mathbb{N}$ starting at $0$.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.WeakProduct`

**Lean:** `AnalysisBase.FunctionalAnalysis.weakly_tendsto_prod_iff`, in `AnalysisBase.FunctionalAnalysis.WeakProduct`

```lean
AnalysisBase.FunctionalAnalysis.weakly_tendsto_prod_iff.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {u : ℕ → X × Y}
  {z : X × Y} :
  (∀ (f : StrongDual ℝ (X × Y)), Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f z))) ↔
    (∀ (fx : StrongDual ℝ X), Filter.Tendsto (fun n => fx (u n).1) Filter.atTop (nhds (fx z.1))) ∧
      ∀ (fy : StrongDual ℝ Y), Filter.Tendsto (fun n => fy (u n).2) Filter.atTop (nhds (fy z.2))
```

**Proof record:** [[Weakly-Tendsto-Prod-Iff.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
