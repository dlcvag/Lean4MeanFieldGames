---
type: "definition"
title: "Discrete-time Markov kernel"
summary: "A row-stochastic transition matrix whose rows lie in the finite-state probability simplex."
tags: ["mfg", "finite-state", "markov"]
aliases: []
lean: ["MFG.FiniteState.IsMarkovKernel"]
sources: ["gomesDiscreteTimeFinite2010"]
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type. A matrix $P : \iota \to \iota \to \mathbb{R}$ is a discrete-time Markov kernel if for every $i \in \iota$, the row $j \mapsto P_{ij}$ belongs to the [[Finite-State-Probability-Simplex|finite-state probability simplex]] $\Delta(\iota)$.

## Why it matters

In discrete-time finite-state mean-field games, each player selects a transition probability vector in $\Delta(\iota)$ at each state and time step. Row-stochasticity guarantees that the forward pushforward maps $\Delta(\iota)$ into itself.

## Proof idea

This is a definition; no proof is required.

## Fidelity

Matches Gomes, Mohr, and Souza (2010), Section 2, p. 310, where a transition matrix $P$ has nonnegative entries and rows summing to $1$.

Vacuity check: for nonempty $\iota$, the identity matrix (or any uniform transition matrix) satisfies `IsMarkovKernel`; for empty $\iota$, the universal quantifier over $i \in \iota$ holds vacuously for the unique empty matrix. No derivative, integral, or division appears in the definition. This definition currently resides in `lean/MFG/FiniteState/Basic.lean` rather than `lean/MFG/Spec/`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.FiniteState.IsMarkovKernel`, in `MFG.Spec.FiniteState.Basic`

```lean
MFG.FiniteState.IsMarkovKernel.{u_1} {ι : Type u_1} [Fintype ι] (P : ι → ι → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
