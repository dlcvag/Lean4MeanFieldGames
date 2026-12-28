---
type: "theorem"
title: "Positivity of the Product of Commuting Positive Operators"
summary: "If A and B are commuting bounded positive operators on a Hilbert space, then their product AB is positive."
tags: ["functional-analysis", "hilbert-space", "positive-operators"]
aliases: ["Positive-Product-Of-Commuting-Positive", "Friedman Corollary 6.6.2"]
lean: ["AnalysisBase.FunctionalAnalysis.isPositive_mul_of_commute"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.PositiveOperators"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $H$ be a Hilbert space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, and let $A, B \in \mathcal{L}(H)$ be bounded positive operators. If $A$ and $B$ commute ($A B = B A$), then their product $A B$ is a bounded positive operator.

## Why it matters

Preservation of positivity under commuting products is the key algebraic step in Vigier's monotone convergence theorem for self-adjoint operators and in elementary spectral theory over both $\mathbb{R}$ and $\mathbb{C}$.

## Proof idea

Since $A$ and $B$ are self-adjoint and commute, $A B$ is self-adjoint. By the series-of-squares representation (`exists_real_polynomial_tendsto_sum_sq`), there exist real polynomials $(p_n)$ such that $\sum_{n < N} T_n^2 x \to A x$ for every $x \in H$, where $T_n = p_n(A)$ is self-adjoint and commutes with $B$. For each $n$, $\operatorname{Re}\langle B T_n^2 x, x \rangle = \operatorname{Re}\langle T_n B T_n x, x \rangle = \operatorname{Re}\langle B (T_n x), T_n x \rangle \ge 0$ by positivity of $B$. Summing over $n < N$ and letting $N \to \infty$ gives $\operatorname{Re}\langle A B x, x \rangle = \operatorname{Re}\langle B A x, x \rangle \ge 0$.

## Fidelity

- **Source:** Avner Friedman, *Foundations of Modern Analysis* (Dover, 1982), Chapter 6, Section 6.6, Corollary 6.6.2, printed p. 222.
- **Differences:** Stated uniformly over `[RCLike 𝕜]` (`ℝ` or `ℂ`), with $AB = BA$ expressed as `Commute A B` and positivity as `ContinuousLinearMap.IsPositive`.
- **Vacuity check:** The hypotheses (`A.IsPositive`, `B.IsPositive`, `Commute A B`) are standard and non-vacuous, and the conclusion `(A * B).IsPositive` establishes both self-adjointness and nonnegativity of the quadratic form.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.PositiveOperators`

**Lean:** `AnalysisBase.FunctionalAnalysis.isPositive_mul_of_commute`, in `AnalysisBase.FunctionalAnalysis.PositiveOperators`

```lean
AnalysisBase.FunctionalAnalysis.isPositive_mul_of_commute.{u_1, u_2} {𝕜 : Type u_1} {H : Type u_2}
  [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {A B : H →L[𝕜] H}
  (hA : A.IsPositive) (hB : B.IsPositive) (hAB : Commute A B) : (A * B).IsPositive
```

**Proof record:** [[Positive-Product-Of-Commuting-Positive.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
