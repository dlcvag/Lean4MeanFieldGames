---
type: "theorem"
title: "Eigenvalues of a complex linear isometry lie on the unit circle"
summary: "Every eigenvalue of a norm-preserving continuous C-linear operator on a complex normed space has modulus 1."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.eigenvalues_subset_sphere_of_isometry"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.SpectrumBasics"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ be a complex normed vector space and let $T : E \to E$ be a continuous $\mathbb{C}$-linear operator such that $\|T u\| = \|u\|$ for all $u \in E$. Then
$$\{\mu \in \mathbb{C} : \text{there exists } x \in E \setminus \{0\} \text{ with } T x = \mu x\} \subseteq \{\lambda \in \mathbb{C} : |\lambda| = 1\}.$$

## Why it matters

Isometric evolution steps and shift operators preserve norms, constraining all discrete modes neither to grow nor to decay in amplitude.

## Proof idea

If $T x = \mu x$ with $x \neq 0$, then $\|x\| = \|T x\| = \|\mu x\| = |\mu| \|x\|$. Dividing by $\|x\| > 0$ yields $|\mu| = 1$.

## Fidelity

Brezis (2011), Proposition 11.37, first assertion, printed p. 370. Brezis states Proposition 11.37 on a complex Hilbert space $H$; the Lean declaration generalizes to any complex normed space `E` without requiring an inner product or completeness, and writes the unit circle $S^1$ as `Metric.sphere (0 : ℂ) 1`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SpectrumBasics`

**Lean:** `AnalysisBase.FunctionalAnalysis.eigenvalues_subset_sphere_of_isometry`, in `AnalysisBase.FunctionalAnalysis.SpectrumBasics`

```lean
AnalysisBase.FunctionalAnalysis.eigenvalues_subset_sphere_of_isometry.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℂ E] {T : E →L[ℂ] E} (hT : ∀ (u : E), ‖T u‖ = ‖u‖) :
  {μ | ∃ x, x ≠ 0 ∧ T x = μ • x} ⊆ Metric.sphere 0 1
```

**Proof record:** [[Isometry-Eigenvalues-On-Circle.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
