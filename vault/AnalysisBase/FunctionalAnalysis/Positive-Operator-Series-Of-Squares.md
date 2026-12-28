---
type: "theorem"
title: "Series-of-Squares Representation of a Positive Operator"
summary: "Every bounded positive operator A on a Hilbert space is the strong limit of a series of squares of real polynomials in A."
tags: ["functional-analysis", "hilbert-space", "positive-operators"]
aliases: ["Positive-Operator-Series-Of-Squares", "Friedman Lemma 6.6.1"]
lean: ["AnalysisBase.FunctionalAnalysis.exists_real_polynomial_tendsto_sum_sq"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.PositiveOperators"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $H$ be a Hilbert space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, and let $A \in \mathcal{L}(H)$ be a bounded positive operator. Then there exists a sequence of polynomials $(p_n)_{n \in \mathbb{N}}$ in $\mathbb{R}[X]$ such that the series of squares $\sum_{n=0}^{\infty} p_n(A)^2$ converges strongly to $A$: for every $x \in H$,

$$\sum_{n=0}^{N-1} p_n(A)^2 x \to A x \qquad \text{as } N \to \infty.$$

## Why it matters

Representing a positive operator as a strongly convergent sum of squares of real polynomials in itself gives an elementary route—without invoking the spectral theorem—to positivity of products of commuting positive operators and to Vigier's monotone convergence theorem.

## Proof idea

If $A = 0$, take $p_n = 0$. Otherwise, rescale to $B_0 = \|A\|^{-1} A$ (so $0 \le B_0 \le I$) and define the polynomial recursion $B_{n+1} = B_n - B_n^2$. Induction via $B_{n+1} = (I - B_n) B_n (I - B_n) + B_n (I - B_n) B_n$ and $I - B_{n+1} = (I - B_n) + B_n^2$ shows $0 \le B_n \le I$ for all $n$. Telescoping gives $\sum_{k=0}^{N-1} B_k^2 = B_0 - B_N$, so $\sum_{k=0}^{N-1} \|B_k x\|^2 \le \operatorname{Re}\langle B_0 x, x \rangle$, whence $B_N x \to 0$ and $\sum_{k=0}^{N-1} B_k^2 x \to B_0 x$; multiplying by $\|A\|$ recovers $A x$ with $p_n = \sqrt{\|A\|} \, q_n$.

## Fidelity

- **Source:** Avner Friedman, *Foundations of Modern Analysis* (Dover, 1982), Chapter 6, Section 6.6, Lemma 6.6.1, printed pp. 221–222.
- **Differences:** Sequences are indexed by $\mathbb{N}$ starting at $0$ instead of $1$, the Hilbert space is over any `[RCLike 𝕜]` (`ℝ` or `ℂ`), and each polynomial evaluation is written `aeval A ((p n).map (algebraMap ℝ 𝕜))` for `p n : ℝ[X]`.
- **Vacuity check:** `A.IsPositive` is Mathlib's `ContinuousLinearMap.IsPositive` (`IsSelfAdjoint A ∧ ∀ x, 0 ≤ RCLike.re ⟪A x, x⟫_𝕜`), which agrees with Friedman's positivity on complete inner product spaces; both $A = 0$ and $H = \{0\}$ are handled cleanly.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.PositiveOperators`

**Lean:** `AnalysisBase.FunctionalAnalysis.exists_real_polynomial_tendsto_sum_sq`, in `AnalysisBase.FunctionalAnalysis.PositiveOperators`

```lean
AnalysisBase.FunctionalAnalysis.exists_real_polynomial_tendsto_sum_sq.{u_1, u_2} {𝕜 : Type u_1}
  {H : Type u_2} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {A : H →L[𝕜] H} (hA : A.IsPositive) :
  ∃ p,
    ∀ (x : H),
      Filter.Tendsto
        (fun N =>
          ∑ n ∈ Finset.range N,
            ((Polynomial.aeval A) (Polynomial.map (algebraMap ℝ 𝕜) (p n)) ^ 2) x)
        Filter.atTop (nhds (A x))
```

**Proof record:** [[Positive-Operator-Series-Of-Squares.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
