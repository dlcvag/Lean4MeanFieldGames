---
type: "definition"
title: "Finite-state probability simplex"
summary: "The set of componentwise nonnegative vectors on a finite state space summing to one."
tags: ["mfg", "finite-state"]
aliases: []
lean: ["MFG.FiniteState.ProbSimplex"]
sources: ["gomesDiscreteTimeFinite2010", "gomesContinuousTimeFinite2013"]
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type. The finite-state probability simplex $\Delta(\iota) \subseteq (\iota \to \mathbb{R})$ is the set of all functions $m : \iota \to \mathbb{R}$ such that $m_i \ge 0$ for every $i \in \iota$ and $\sum_{i \in \iota} m_i = 1$.

## Why it matters

Every population distribution in discrete-time, continuous-time, and stationary finite-state mean-field games lives in $\Delta(\iota)$. Representing it directly as a subset of $\iota \to \mathbb{R}$ lets simplex compactness, convexity, variational inequalities, and Banach contractions be formulated in the standard finite-dimensional normed space $\iota \to \mathbb{R}$.

## Proof idea

This is a definition; no proof is required.

## Fidelity

Matches Gomes, Mohr, and Souza (2010), Section 2, p. 310, and Gomes, Mohr, and Souza (2013), Section 2, p. 102, where distributions over a finite state space are represented as nonnegative vectors with unit sum. In Lean, `ProbSimplex ι` is defined directly in `ι → ℝ` rather than via Mathlib's `stdSimplex` API, and works for any `[Fintype ι]` without requiring `[DecidableEq ι]`.

Vacuity check: when $\iota$ is nonempty, every standard basis vector lies in $\Delta(\iota)$; when $\iota$ is empty, $\sum_{i \in \iota} m_i = 0 \neq 1$, so $\Delta(\iota) = \emptyset$, as mathematically expected. No derivative, integral, or division appears in the definition. This definition currently resides in `lean/MFG/FiniteState/Basic.lean` rather than `lean/MFG/Spec/`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.FiniteState.ProbSimplex`, in `MFG.Spec.FiniteState.Basic`

```lean
MFG.FiniteState.ProbSimplex.{u_1} (ι : Type u_1) [Fintype ι] : Set (ι → ℝ)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
