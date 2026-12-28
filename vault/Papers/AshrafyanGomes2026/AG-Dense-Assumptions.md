---
type: "definition"
title: "Assumptions A2 and A3 on $\\Omega$ and $\\psi_b$"
summary: "$\\Omega$ is a bounded, simply connected open set with Lipschitz boundary, and the lifting $\\psi_b\\in W^{1,1}$ has $TD^2\\psi_b\\in L^1$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.DenseAssumptions", "CrowdCollision.DenseAssumptions.mk"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega\subseteq\mathbb{R}^2$ and $\psi_b:\mathbb{R}^2\to\mathbb{R}$. The pair satisfies the **dense assumptions** if
- $\Omega$ is open, bounded and connected, and simply connected as a topological space;
- $\Omega$ has a [[AG-Lipschitz-Boundary|Lipschitz boundary]];
- $\psi_b\in$ [[AG-Class-A|$\mathcal A$]] with lifting $\psi_b$, that is, $\psi_b\in$ [[AG-W11|$W^{1,1}(\Omega)$]] and $TD^2\psi_b\in L^1(\Omega;\mathbb{R}^2)$ ([[AG-TD2-Density]]); the condition $\psi_b-\psi_b\in$ [[AG-W110|$W^{1,1}_0(\Omega)$]] is automatic for the zero function.

It is a predicate on every pair $(\Omega,\psi_b)$, true or false, with no value outside its meaning. Only the values of $\psi_b$ on $\Omega$ matter.

## Why it matters

It is the hypothesis "under Assumptions A2 and A3" of [[AG-Relaxed-Compactness]], [[AG-Relaxed-Sublevels]] and [[AG-Relaxed-Existence]].

## Fidelity

Assumptions A2 (`ass:dense_boundary`, line 611) and A3 (`ass:dense_lifting`, line 726). The paper gives boundary data through a flux $j$ on $\Gamma$ with $\int_\Gamma j=0$, its primitive $\bar j$ and a lifting $\psi_b\in W^{1,1}(\Omega)$ with $TD^2\psi_b\in L^1$ and trace $\bar j$. Every result of Sections 4–6 uses the data only through the lifting (CONVENTIONS, "Boundary data"), so the Lean takes $\psi_b$ as the datum: the flux, its integral and the existence of a lifting are not stated. This is a reading, not a weakening of the results. A2 is read as openness together with the other conditions, since the paper's "domain" is an open connected set.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.DenseAssumptions`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.DenseAssumptions (Ω : Set (ℝ × ℝ)) (ψb : ℝ × ℝ → ℝ) : Prop
```

## Lean dependencies

- [[AG-Class-A]]
- [[AG-Lipschitz-Boundary]]
<!-- generated:end -->
