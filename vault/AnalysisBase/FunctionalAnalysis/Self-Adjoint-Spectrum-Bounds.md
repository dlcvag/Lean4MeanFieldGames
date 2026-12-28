---
type: "theorem"
title: "Spectrum Bounds and Norm of a Bounded Self-Adjoint Operator"
summary: "For a bounded self-adjoint operator T on a nontrivial real Hilbert space, the spectrum lies in [m, M] with endpoints m, M in the spectrum and ||T|| = max(|m|, |M|)."
tags: ["analysis", "functional-analysis", "hilbert-spaces", "spectral-theory"]
aliases: ["Brezis Proposition 6.9", "Brezis Corollary 6.10"]
lean: ["AnalysisBase.FunctionalAnalysis.selfAdjoint_spectrum_bounds"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.SpectralCompact"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $H$ be a nontrivial real Hilbert space and let $T \in \mathcal{L}(H)$ be a bounded self-adjoint operator. Define

$$m = \inf_{\|u\| = 1} \langle T u, u \rangle \qquad \text{and} \qquad M = \sup_{\|u\| = 1} \langle T u, u \rangle.$$

Then:
- $\sigma(T) \subseteq [m, M]$;
- $m \in \sigma(T)$ and $M \in \sigma(T)$;
- $\|T\| = \max(\lvert m \rvert, \lvert M \rvert)$.

## Why it matters

This locates the spectrum of a bounded self-adjoint operator precisely inside its numerical range and shows that the spectral radius coincides with the operator norm, which is the starting point for constructing an eigenbasis of compact self-adjoint operators.

## Proof idea

Shifting by $m I$ gives a nonnegative symmetric operator $S = T - m I$ with $\|S\| = M - m$ (via `norm_eq_iSup_rayleighQuotient`). Every $\mu \in \sigma(T)$ satisfies $\mu - m \in \sigma(S)$, so $\mu - m \le \|S\| = M - m$, i.e., $\mu \le M$; moreover $\|S\| \in \sigma(S)$ yields $M \in \sigma(T)$. Applying the same argument to $-T$ gives $m \le \mu$ and $m \in \sigma(T)$, and the Rayleigh-quotient norm formula gives $\|T\| = \max(\lvert m \rvert, \lvert M \rvert)$.

## Fidelity

This combines Brezis (2011), Proposition 6.9 and Corollary 6.10, printed p. 165. `[Nontrivial H]` is required so that the unit sphere `Metric.sphere (0 : H) 1` is nonempty (on $H = \{0\}$, `σ(0) = ∅` while `⨅` and `⨆` on `ℝ` default to `0`). Vacuity check: holds for any bounded self-adjoint operator on any nontrivial real Hilbert space (e.g., $T = I$ on $\mathbb{R}$), with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SpectralCompact`

**Lean:** `AnalysisBase.FunctionalAnalysis.selfAdjoint_spectrum_bounds`, in `AnalysisBase.FunctionalAnalysis.SpectralCompact`

```lean
AnalysisBase.FunctionalAnalysis.selfAdjoint_spectrum_bounds.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] (T : H →L[ℝ] H)
  (hT : IsSelfAdjoint T) :
  have m := ⨅ u, inner ℝ (T ↑u) ↑u;
  have M := ⨆ u, inner ℝ (T ↑u) ↑u;
  spectrum ℝ T ⊆ Set.Icc m M ∧ m ∈ spectrum ℝ T ∧ M ∈ spectrum ℝ T ∧ ‖T‖ = max |m| |M|
```

**Proof record:** [[Self-Adjoint-Spectrum-Bounds.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
