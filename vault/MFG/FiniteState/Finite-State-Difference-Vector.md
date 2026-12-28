---
type: "definition"
title: "Finite-state difference vector"
summary: "The state-indexed finite difference vector measuring value differences from a base state."
tags: ["mfg", "finite-state"]
aliases: []
lean: ["MFG.FiniteState.stateDiff"]
sources: ["gomesContinuousTimeFinite2013", "GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a type, let $u : \iota \to \mathbb{R}$, and let $i \in \iota$. The finite-state difference vector $\Delta_i u : \iota \to \mathbb{R}$ at state $i$ is defined by
$$
(\Delta_i u)_j = u_j - u_i
$$
for all $j \in \iota$.

## Why it matters

The vector $\Delta_i u$ plays the role of the spatial gradient $D_x u$ in continuous-time and stationary finite-state Hamilton–Jacobi equations, and appears in the weak generator identity and Lasry–Lions duality identities.

## Proof idea

This is a definition; no proof is required.

## Fidelity

Matches Gomes, Mohr, and Souza (2013), Section 2, eq. (3), p. 103, and serves as the finite-state counterpart of $D_x u$ in Gomes, Pimentel, and Voskanyan (2016), Section 1.1.1, eq. (1.9), printed p. 10. Whereas Gomes, Mohr, and Souza (2013) index $\Delta_i u$ by $j \neq i$ (an $(n - 1)$-vector), the Lean definition indexes by all $j \in \iota$ with $(\Delta_i u)_i = u_i - u_i = 0$; this is equivalent whenever Hamiltonians are differentiated along $\{q \mid q_i = 0\}$ or paired against zero-row-sum rate matrices.

Vacuity check: total function on any type $\iota$ with no hypotheses, derivatives, integrals, or divisions. This definition currently resides in `lean/MFG/FiniteState/Basic.lean` rather than `lean/MFG/Spec/`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.FiniteState.stateDiff`, in `MFG.Spec.FiniteState.Basic`

```lean
MFG.FiniteState.stateDiff.{u_1} {ι : Type u_1} (u : ι → ℝ) (i : ι) : ι → ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
