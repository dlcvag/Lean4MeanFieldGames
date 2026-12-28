---
type: "theorem"
title: "Operator-norm limits of finite-rank operators are compact"
summary: "A continuous linear operator into a real Banach space that is an operator-norm limit of finite-rank operators maps the closed unit ball to a relatively compact set."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.isCompact_closure_image_closedBall_of_tendsto_finiteRank"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.CompactOperatorBasics"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ be a real normed vector space, let $F$ be a real Banach space, let $(T_n)_{n \in \mathbb{N}}$ be a sequence of continuous $\mathbb{R}$-linear operators from $E$ to $F$, and let $T : E \to F$ be a continuous $\mathbb{R}$-linear operator. Assume that the range $T_n(E)$ is finite-dimensional over $\mathbb{R}$ for every $n \in \mathbb{N}$ and that $\|T_n - T\| \to 0$ as $n \to \infty$. Then the closure $\overline{T(B_E)}$ in $F$ of the image of the closed unit ball $B_E = \{x \in E : \|x\| \le 1\}$ is compact.

## Why it matters

Galerkin projections, truncated Fourier series, and mollified integral kernels are finite-rank approximations; showing operator-norm convergence to a target operator $T$ is one of the standard ways to establish compactness of $T$ in PDE and spectral theory.

## Proof idea

Each $T_n$ factors continuously through its finite-dimensional (hence locally compact) range, so $T_n$ is a compact operator. Because $F$ is complete, the space of compact operators from $E$ to $F$ is closed in the operator-norm topology, so $T$ is a compact operator and therefore $\overline{T(B_E)}$ is compact.

## Fidelity

Brezis (2011), Corollary 6.2, printed p. 157. Brezis assumes throughout Chapter 6 that both $E$ and $F$ are Banach spaces; completeness of $E$ is unnecessary and is omitted in Lean, while completeness of $F$ (`[CompleteSpace F]`) is kept. Compactness of $T \in \mathcal{K}(E, F)$ is written directly in Brezis's definition from the same page: `IsCompact (closure (T '' Metric.closedBall (0 : E) 1))`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.CompactOperatorBasics`

**Lean:** `AnalysisBase.FunctionalAnalysis.isCompact_closure_image_closedBall_of_tendsto_finiteRank`, in `AnalysisBase.FunctionalAnalysis.CompactOperatorBasics`

```lean
AnalysisBase.FunctionalAnalysis.isCompact_closure_image_closedBall_of_tendsto_finiteRank.{u_1, u_2}
  {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] (Tn : ℕ → E →L[ℝ] F) (T : E →L[ℝ] F)
  (hfin : ∀ (n : ℕ), FiniteDimensional ℝ ↥(↑(Tn n)).range)
  (hlim : Filter.Tendsto (fun n => ‖Tn n - T‖) Filter.atTop (nhds 0)) :
  IsCompact (closure (⇑T '' Metric.closedBall 0 1))
```

**Proof record:** [[Limit-Of-Finite-Rank-Is-Compact.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
