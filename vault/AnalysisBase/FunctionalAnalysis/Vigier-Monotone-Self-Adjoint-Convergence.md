---
type: "theorem"
title: "Vigier's Monotone Convergence Theorem for Commuting Self-Adjoint Operators"
summary: "A monotone-increasing sequence of pairwise commuting bounded self-adjoint operators bounded above by a commuting self-adjoint operator converges strongly to a bounded self-adjoint operator."
tags: ["functional-analysis", "hilbert-space", "positive-operators", "self-adjoint"]
aliases: ["Vigier-Monotone-Self-Adjoint-Convergence", "Friedman Corollary 6.6.3"]
lean: ["AnalysisBase.FunctionalAnalysis.exists_isSelfAdjoint_tendsto_of_monotone_commute"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.PositiveOperators"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $H$ be a Hilbert space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. Let $(A_n)_{n \in \mathbb{N}}$ be a monotone-increasing sequence ($A_m \le A_n$ whenever $m \le n$) of pairwise commuting bounded self-adjoint operators on $H$, and let $B \in \mathcal{L}(H)$ be a bounded self-adjoint operator commuting with every $A_n$ and satisfying $A_n \le B$ for all $n \in \mathbb{N}$. Then there exists a bounded self-adjoint operator $L \in \mathcal{L}(H)$ such that $(A_n)$ converges strongly to $L$:

$$A_n x \to L x \qquad \text{as } n \to \infty \text{ for every } x \in H.$$

## Why it matters

Vigier's theorem is the operator-theoretic analogue of the monotone convergence theorem for bounded sequences of real numbers, and is used to construct spectral projections and functional calculi for self-adjoint operators.

## Proof idea

Set $T_n = B - A_n$, which is a decreasing sequence of pairwise commuting positive operators. For any $x \in H$ and $m \le n$, positivity of the commuting products $(T_m - T_n) T_m$ and $(T_m - T_n) T_n$ implies that $s_n = \operatorname{Re}\langle T_n^2 x, x \rangle = \|T_n x\|^2$ is nonnegative and nonincreasing, hence Cauchy, and satisfies $\|T_m x - T_n x\|^2 \le s_m - s_n$. Thus $(T_n x)$—and hence $(A_n x)$—is Cauchy in $H$ for every $x$. By completeness and the Banach–Steinhaus theorem (`continuousLinearMapOfTendsto`), the pointwise limit defines a bounded linear operator $L$, which is self-adjoint by passing to the limit in $\langle A_n x, y \rangle = \langle x, A_n y \rangle$.

## Fidelity

- **Source:** Avner Friedman, *Foundations of Modern Analysis* (Dover, 1982), Chapter 6, Section 6.6, Corollary 6.6.3, printed p. 223.
- **Differences:** Sequences are indexed by $\mathbb{N}$ starting at $0$ rather than $1$, and the Hilbert space is over any `[RCLike 𝕜]` (`ℝ` or `ℂ`). Both `∀ n, IsSelfAdjoint (A n)` and `IsSelfAdjoint B` are stated explicitly (as in Friedman) because Mathlib's Loewner order `A ≤ B` only requires `(B - A).IsPositive` and does not force `A` or `B` to be self-adjoint.
- **Vacuity check:** All hypotheses are non-vacuous and satisfied by standard bounded monotone sequences of commuting self-adjoint operators (for example diagonal operators on $\ell^2$); no degenerate conventions appear.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.PositiveOperators`

**Lean:** `AnalysisBase.FunctionalAnalysis.exists_isSelfAdjoint_tendsto_of_monotone_commute`, in `AnalysisBase.FunctionalAnalysis.PositiveOperators`

```lean
AnalysisBase.FunctionalAnalysis.exists_isSelfAdjoint_tendsto_of_monotone_commute.{u_1, u_2}
  {𝕜 : Type u_1} {H : Type u_2} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {A : ℕ → H →L[𝕜] H} {B : H →L[𝕜] H} (hA : ∀ (n : ℕ), IsSelfAdjoint (A n))
  (hmono : Monotone A) (hAA : ∀ (m n : ℕ), Commute (A m) (A n)) (hB : IsSelfAdjoint B)
  (hBA : ∀ (n : ℕ), Commute B (A n)) (hAB : ∀ (n : ℕ), A n ≤ B) :
  ∃ L, IsSelfAdjoint L ∧ ∀ (x : H), Filter.Tendsto (fun n => (A n) x) Filter.atTop (nhds (L x))
```

**Proof record:** [[Vigier-Monotone-Self-Adjoint-Convergence.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
