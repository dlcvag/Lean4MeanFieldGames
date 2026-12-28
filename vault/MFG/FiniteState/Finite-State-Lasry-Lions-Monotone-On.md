---
type: "definition"
title: "Finite-state Lasry–Lions monotonicity"
summary: "Nonnegativity of the Euclidean pairing of operator differences with distribution differences on a set."
tags: ["mfg", "finite-state", "monotonicity"]
aliases: []
lean: ["MFG.FiniteState.IsLasryLionsMonotoneOn"]
sources: ["gomesDiscreteTimeFinite2010", "gomesContinuousTimeFinite2013", "GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type, let $K \subseteq (\iota \to \mathbb{R})$, and let $F : (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$. The operator $F$ is Lasry–Lions monotone on $K$ if for all $m_1, m_2 \in K$,
$$
0 \le \sum_{i \in \iota} (F_i(m_1) - F_i(m_2))(m_{1,i} - m_{2,i}).
$$

## Why it matters

Lasry–Lions monotonicity expresses congestion or crowd aversion in mean-field games. On the probability simplex $\Delta(\iota)$, it yields existence of variational equilibria and combines with strict Hamiltonian convexity or strict minimizer uniqueness to prove uniqueness of MFG solutions.

## Proof idea

This is a definition; no proof is required.

## Fidelity

Matches Gomes, Mohr, and Souza (2010), Section 2.2, p. 313, and Gomes, Mohr, and Souza (2013), Section 5, p. 118, and is the finite-state counterpart of Gomes, Pimentel, and Voskanyan (2016), Section 1.1.5, eq. (1.22), printed p. 13 (non-strict form).

Vacuity check: satisfied by $F = 0$ or $F = \mathrm{id}$ on any set $K$. No derivative, integral, or division appears. This definition currently resides in `lean/MFG/FiniteState/Basic.lean` rather than `lean/MFG/Spec/`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.FiniteState.IsLasryLionsMonotoneOn`, in `MFG.Spec.FiniteState.Basic`

```lean
MFG.FiniteState.IsLasryLionsMonotoneOn.{u_1} {ι : Type u_1} [Fintype ι] (K : Set (ι → ℝ))
  (F : (ι → ℝ) → ι → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
