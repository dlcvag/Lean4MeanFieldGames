---
type: "theorem"
title: "Spectrum of a non-surjective complex linear isometry is the closed unit disc"
summary: "For a non-surjective norm-preserving continuous C-linear operator on a complex Banach space, the spectrum equals the closed unit disc."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.spectrum_eq_closedBall_of_isometry"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.SpectrumBasics"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ be a complex Banach space, let $T : E \to E$ be a continuous $\mathbb{C}$-linear operator such that $\|T u\| = \|u\|$ for all $u \in E$ and $T$ is not surjective, and let $I : E \to E$ denote the identity operator. Then
$$\{\mu \in \mathbb{C} : T - \mu I \text{ is not bijective}\} = \{\lambda \in \mathbb{C} : |\lambda| \le 1\}.$$

## Why it matters

This result explains why unilateral shifts and non-invertible isometric semigroups have full closed-disc spectrum $\{|\lambda| \le 1\}$ even when their set of eigenvalues is empty or restricted to the unit circle.

## Proof idea

Non-surjectivity of $T$ implies $E$ is nontrivial and $0 \in \sigma(T)$, while $\|T\| \le 1$ gives $\sigma(T) \subseteq \{|\lambda| \le 1\}$. For any $\lambda$ in the open unit disc $\{|z| < 1\}$ outside $\sigma(T)$, the lower bound $\|(T - \lambda I)x\| \ge (1 - |\lambda|)\|x\|$ bounds $\|(T - \lambda I)^{-1}\| \le (1 - |\lambda|)^{-1}$, preventing points of $\{|z| < 1\} \setminus \sigma(T)$ from accumulating on $\sigma(T) \cap \{|z| < 1\}$; connectedness of the open unit disc forces $\{|z| < 1\} \subseteq \sigma(T)$, and closedness of $\sigma(T)$ gives equality on $\{|\lambda| \le 1\}$.

## Fidelity

Brezis (2011), Proposition 11.37, third assertion, printed p. 370. Brezis states Proposition 11.37 for a complex Hilbert space $H$, writing "if $T$ is not a unitary operator" under the standing hypothesis that $T$ is an isometry; in Lean this is generalized to any complex Banach space `E` with `(hT : ∀ u, ‖T u‖ = ‖u‖)` and `(hns : ¬ Function.Surjective T)`, and the closed unit disc is `Metric.closedBall (0 : ℂ) 1`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SpectrumBasics`

**Lean:** `AnalysisBase.FunctionalAnalysis.spectrum_eq_closedBall_of_isometry`, in `AnalysisBase.FunctionalAnalysis.SpectrumBasics`

```lean
AnalysisBase.FunctionalAnalysis.spectrum_eq_closedBall_of_isometry.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E}
  (hT : ∀ (u : E), ‖T u‖ = ‖u‖) (hns : ¬Function.Surjective ⇑T) :
  {μ | ¬Function.Bijective ⇑(T - μ • 1)} = Metric.closedBall 0 1
```

**Proof record:** [[Isometry-Spectrum-Closed-Disc.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
