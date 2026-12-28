---
type: "definition"
title: "Flat part of a function at its minimum"
summary: "A function on R^n has a flat part at its minimum if the set of its global minimum points has nonempty interior."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.HasFlatPartAtMin"]
task: ""
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---
## Statement

A function $f : \mathbb{R}^n \to \mathbb{R}$ **has a flat part at its minimum** if the set $\{p : f(q) \ge f(p) \text{ for all } q\}$ of its global minimum points has nonempty interior.

## Why it matters

For the mechanical Hamiltonian $\frac12 \lvert p \rvert^2 - V(y)$ the [[Effective-Hamiltonian]] attains its minimum $-\min V$ at $0$ ([[Effective-Hamiltonian-Mechanical-Minimum]]), and whether it is flat there depends on the geometry of the zero set of $V - \min V$: it is flat when that set is trapped in a cell ([[Effective-Hamiltonian-Flat-Part]]) and need not be otherwise ([[Effective-Hamiltonian-Split-No-Flat-Part]]).

## Behaviour

When $f$ attains its minimum at $p_0$ the condition says that $\{f = f(p_0)\}$ has nonempty interior. When $f$ attains no minimum the set is empty, so the predicate is false; no junk minimum value is used. Constant functions have a flat part; strictly convex ones do not when $n \ge 1$. For $n = 0$ every function has one, since $\mathbb{R}^0$ is a point and is open.

## Fidelity

Tran (2021), Definition 4.22, `chapter-periodic.tex`, lines 1238–1242. The book says that $\overline{H}$ has a flat part at its minimum value if $\{\overline{H} = \min \overline{H}\}$ has nonempty interior; here the definition is for any function, and the set of minimum points replaces the level set of $\min f$, which says the same when the minimum is attained and avoids the junk value of an infimum that is not attained.

Vacuity check: satisfiable (constant functions) and not always true ($\lvert p \rvert^2$ for $n \ge 1$).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.HasFlatPartAtMin`, in `PDEBase.Spec.HamiltonJacobi.FlatParts`

```lean
PDEBase.HamiltonJacobi.HasFlatPartAtMin {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
