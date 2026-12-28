---
type: "definition"
title: "Finite-state strict Lasry–Lions monotonicity"
summary: "Strict positivity of the Euclidean pairing of operator differences with distribution differences for distinct points of a set."
tags: ["mfg", "finite-state", "monotonicity"]
aliases: []
lean: ["MFG.FiniteState.IsStrictlyLasryLionsMonotoneOn"]
sources: ["GPV", "gomesContinuousTimeFinite2013"]
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type, let $K \subseteq (\iota \to \mathbb{R})$, and let $F : (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$. The operator $F$ is strictly Lasry–Lions monotone on $K$ if for all $m_1, m_2 \in K$ with $m_1 \neq m_2$,
$$
0 < \sum_{i \in \iota} (F_i(m_1) - F_i(m_2))(m_{1,i} - m_{2,i}).
$$

## Why it matters

Strict Lasry–Lions monotonicity on the probability simplex forces two equilibrium distributions in the Lasry–Lions duality identity to coincide, yielding uniqueness for stationary ergodic, stationary discounted, and continuous-time finite-state mean-field games as well as simplex variational equilibria.

## Proof idea

This is a definition; no proof is required.

## Fidelity

Matches Gomes, Pimentel, and Voskanyan (2016), Section 1.1.5, eq. (1.22), printed p. 13, and Gomes, Mohr, and Souza (2013), Section 5, Assumption 4, p. 118.

Vacuity check: satisfied by $F = \mathrm{id}$ on any set $K \subseteq (\iota \to \mathbb{R})$. No derivative, integral, or division appears. This definition currently resides in `lean/MFG/FiniteState/Basic.lean` rather than `lean/MFG/Spec/`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.FiniteState.IsStrictlyLasryLionsMonotoneOn`, in `MFG.Spec.FiniteState.Basic`

```lean
MFG.FiniteState.IsStrictlyLasryLionsMonotoneOn.{u_1} {ι : Type u_1} [Fintype ι] (K : Set (ι → ℝ))
  (F : (ι → ℝ) → ι → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
