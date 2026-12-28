---
type: "theorem"
title: "Non-Separability of $\\ell^\\infty$"
summary: "The real Banach space ℓ∞ of bounded sequences is not separable."
tags: ["lp-spaces", "sequence-spaces", "separability"]
aliases: ["Linfty-Sequences-Not-Separable", "Brezis Proposition 11.17"]
lean: ["AnalysisBase.Lp.not_separableSpace_lp_infty"]
challenge: "Challenges.AnalysisBase.Lp.SequenceSpaces"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

The real Banach space $\ell^\infty(\mathbb{N})$ of bounded real sequences equipped with the supremum norm is not separable.

## Why it matters

Non-separability of $\ell^\infty$ is the prototypical counterexample showing that the dual of a separable Banach space ($\ell^1$) need not be separable, and it implies that $\ell^1$ and $\ell^\infty$ are not reflexive.

## Proof idea

Suppose $(a_n)_{n \in \mathbb{N}}$ is a dense sequence in $\ell^\infty$. Define the bounded sequence $b \in \ell^\infty$ diagonally by $b_n = -1$ if $(a_n)_n \ge 0$ and $b_n = 1$ otherwise. Then $\lvert b_n - (a_n)_n \rvert \ge 1$ for every $n \in \mathbb{N}$, so $\|b - a_n\|_\infty \ge 1$ for all $n$, contradicting density.

## Fidelity

- **Source:** Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), Chapter 11, Section 11.3, Proposition 11.17, printed p. 358.
- **Differences:** Sequences are indexed by $\mathbb{N} = \{0, 1, \dots\}$ rather than $\{1, 2, \dots\}$, and $\ell^\infty$ is Mathlib's `lp (fun _ : ℕ => ℝ) ∞`.
- **Vacuity check:** Closed proposition with no hypotheses; directly asserts `¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) ∞)`.

## References

- [@brezisFunctionalAnalysisSobolev2010, Proposition 11.17, p. 358] exact: sequences are indexed by N starting at 0 rather than 1, and ℓ^∞ is Mathlib's `lp (fun _ : ℕ => ℝ) ∞`. Anchor: "is not separable".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.SequenceSpaces`

**Lean:** `AnalysisBase.Lp.not_separableSpace_lp_infty`, in `AnalysisBase.Lp.SequenceSpaces`

```lean
AnalysisBase.Lp.not_separableSpace_lp_infty : ¬TopologicalSpace.SeparableSpace ↥(lp (fun x => ℝ) ⊤)
```

**Proof record:** [[Linfty-Sequences-Not-Separable.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
