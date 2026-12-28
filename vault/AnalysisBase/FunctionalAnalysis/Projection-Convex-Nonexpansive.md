---
type: "theorem"
title: "Nonexpansiveness of the metric projection onto a closed convex set"
summary: "The metric projection onto a nonempty closed convex subset of a real Hilbert space does not increase distances."
tags: ["analysis", "functional-analysis", "hilbert-space", "convex-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.projection_convex_nonexpansive"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.HilbertProjection"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $H$ be a real Hilbert space and let $K \subseteq H$ be a nonempty closed convex subset. Let $f_1, f_2 \in H$ and let $u_1, u_2 \in K$ satisfy
$$
\Vert f_1 - u_1 \Vert = \inf_{w \in K} \Vert f_1 - w \Vert
\qquad \text{and} \qquad
\Vert f_2 - u_2 \Vert = \inf_{w \in K} \Vert f_2 - w \Vert.
$$
Then
$$
\Vert u_1 - u_2 \Vert \le \Vert f_1 - f_2 \Vert.
$$

## Why it matters

Nonexpansiveness of the metric projection onto a closed convex set yields uniqueness and Lipschitz continuity of projections and is the key contraction ingredient in projected-gradient and Stampacchia fixed-point arguments for variational inequalities.

## Proof idea

By the variational characterization of the Hilbert-space projection (`norm_eq_iInf_iff_real_inner_le_zero`), $\langle f_1 - u_1, u_2 - u_1 \rangle \le 0$ and $\langle f_2 - u_2, u_1 - u_2 \rangle \le 0$. Adding these inequalities gives $\langle u_1 - u_2, u_1 - u_2 \rangle \le \langle f_1 - f_2, u_1 - u_2 \rangle$, and applying Cauchy–Schwarz yields $\Vert u_1 - u_2 \Vert \le \Vert f_1 - f_2 \Vert$.

## Fidelity

This is Brezis (2011), Proposition 5.3, printed p. 134. Rather than defining a separate projection map $P_K : H \to K$, the Lean statement specifies $u_1, u_2 \in K$ by the distance-minimizing equations `‖f₁ - u₁‖ = ⨅ w : K, ‖f₁ - w‖` and `‖f₂ - u₂‖ = ⨅ w : K, ‖f₂ - w‖`, matching Mathlib's formulation of Hilbert-space projection (`exists_norm_eq_iInf_of_complete_convex`). The hypotheses `_hKne : K.Nonempty` and `_hKc : IsClosed K` are kept in the signature to match Brezis's statement (and ensure existence of projections in general), although the proof only uses convexity together with the given minimizers $u_1, u_2 \in K$.

Vacuity check: for any nonempty closed convex set $K$ in a real Hilbert space, every $f \in H$ admits a distance minimizer $u \in K$ (`exists_norm_eq_iInf_of_complete_convex`), and `⨅ w : K, ‖f - w‖` is bounded below by $0$ and over a nonempty subtype `K`, so the `sInf` in `ℝ` does not take a junk value.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.HilbertProjection`

**Lean:** `AnalysisBase.FunctionalAnalysis.projection_convex_nonexpansive`, in `AnalysisBase.FunctionalAnalysis.HilbertProjection`

```lean
AnalysisBase.FunctionalAnalysis.projection_convex_nonexpansive.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} (_hKne : K.Nonempty)
  (_hKc : IsClosed K) (hK : Convex ℝ K) {f₁ f₂ u₁ u₂ : H} (hu₁ : u₁ ∈ K) (hu₂ : u₂ ∈ K)
  (hmin₁ : ‖f₁ - u₁‖ = ⨅ w, ‖f₁ - ↑w‖) (hmin₂ : ‖f₂ - u₂‖ = ⨅ w, ‖f₂ - ↑w‖) : ‖u₁ - u₂‖ ≤ ‖f₁ - f₂‖
```

**Proof record:** [[Projection-Convex-Nonexpansive.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
