---
type: "theorem"
title: "Projection onto a closed convex set in a complex Hilbert space"
summary: "Every point in a complex Hilbert space has a unique nearest point in a nonempty closed real-convex subset, characterized by a real-part variational inequality."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.exists_unique_norm_sub_eq_iInf_complex"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.ComplexHilbert"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $H$ be a complex Hilbert space, let $K \subset H$ be a nonempty closed subset that is convex over $\mathbb{R}$, and let $f \in H$. There exists a unique element $u \in K$ such that
$$\|f - u\| = \inf_{v \in K} \|f - v\|,$$
and for every $u \in H$, the conditions $u \in K$ and $\|f - u\| = \inf_{v \in K} \|f - v\|$ hold if and only if $u \in K$ and
$$\operatorname{Re}\langle f - u, v - u \rangle \le 0 \quad \text{for all } v \in K.$$

## Why it matters

Metric projection onto closed convex sets is the geometric prototype of variational inequalities; over $\mathbb{C}$, only the real part of the sesquilinear inner product enters the obtuse-angle characterization, matching complex Stampacchia and monotone-operator formulations.

## Proof idea

Equip $H$ with the underlying real inner product $(x, y)_{\mathbb{R}} = \operatorname{Re}\langle x, y \rangle$, under which $H$ is a real Hilbert space with the same norm and $K$ remains closed and convex. Applying real Hilbert-space projection existence and its obtuse-angle characterization gives existence and the equivalence; testing the inequality for two minimizers $u, w \in K$ against each other yields $\|w - u\|^2 \le 0$, hence uniqueness.

## Fidelity

Brezis (2011), Proposition 11.26, printed pp. 364--365. Brezis also writes $\min_{v \in K} |f - v| = \operatorname{dist}(f, K)$; the Lean declaration writes `‖f - u‖ = ⨅ v : K, ‖f - v‖` (safe because `K.Nonempty` makes the subtype `K` nonempty). Mathlib's complex inner product `⟪·, ·⟫_ℂ` is conjugate-linear in the first variable and linear in the second, opposite to Brezis's `(·, ·)`, which leaves `(⟪f - u, v - u⟫_ℂ).re` unchanged.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.ComplexHilbert`

**Lean:** `AnalysisBase.FunctionalAnalysis.exists_unique_norm_sub_eq_iInf_complex`, in `AnalysisBase.FunctionalAnalysis.ComplexHilbert`

```lean
AnalysisBase.FunctionalAnalysis.exists_unique_norm_sub_eq_iInf_complex.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {K : Set H} (hne : K.Nonempty)
  (hK : IsClosed K) (hconv : Convex ℝ K) (f : H) :
  (∃! u, u ∈ K ∧ ‖f - u‖ = ⨅ v, ‖f - ↑v‖) ∧
    ∀ (u : H), u ∈ K ∧ ‖f - u‖ = ⨅ v, ‖f - ↑v‖ ↔ u ∈ K ∧ ∀ v ∈ K, (inner ℂ (f - u) (v - u)).re ≤ 0
```

**Proof record:** [[Projection-Onto-Convex-Set-Complex.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
