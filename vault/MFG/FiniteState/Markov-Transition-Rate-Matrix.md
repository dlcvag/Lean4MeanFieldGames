---
type: "definition"
title: "Markov transition rate matrix"
summary: "A finite-state infinitesimal generator with nonnegative off-diagonal entries and zero row sums."
tags: ["mfg", "finite-state", "markov"]
aliases: []
lean: ["MFG.FiniteState.IsMarkovRateMatrix"]
sources: ["gomesContinuousTimeFinite2013"]
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type. A matrix $Q : \iota \to \iota \to \mathbb{R}$ is a Markov transition rate matrix if $Q_{ij} \ge 0$ for all $i, j \in \iota$ with $i \neq j$, and $\sum_{j \in \iota} Q_{ij} = 0$ for every $i \in \iota$.

## Why it matters

Continuous-time finite-state players control their jump rates through Markov transition rate matrices. Nonnegative off-diagonal entries together with zero row sums ensure that the forward Kolmogorov equation preserves both total mass and componentwise nonnegativity, and give the comparison principle for the Hamilton–Jacobi ODE.

## Proof idea

This is a definition; no proof is required.

## Fidelity

Matches the standard definition of a continuous-time Markov transition rate matrix (Q-matrix / infinitesimal generator) in Gomes, Mohr, and Souza (2013), Section 2, p. 102. Together, the two clauses imply $Q_{ii} = -\sum_{j \neq i} Q_{ij} \le 0$.

Vacuity check: satisfied by the zero matrix on any finite type $\iota$, and by any standard jump-rate generator. No derivative, integral, or division appears in the definition. This definition currently resides in `lean/MFG/FiniteState/Basic.lean` rather than `lean/MFG/Spec/`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.FiniteState.IsMarkovRateMatrix`, in `MFG.Spec.FiniteState.Basic`

```lean
MFG.FiniteState.IsMarkovRateMatrix.{u_1} {ι : Type u_1} [Fintype ι] (Q : ι → ι → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
