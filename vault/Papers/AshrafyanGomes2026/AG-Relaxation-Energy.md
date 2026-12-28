---
type: "definition"
title: "The relaxation J$_{\\mathrm{rel}}$ of J on $\\mathcal A$"
summary: "The smallest limit inferior of $J[\\psi_k]$ over sequences in $\\mathcal A$ that converge to $\\psi$ in $W^{1,1}$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.relaxEnergy"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\psi_b$ be a lifting and $\psi:\mathbb{R}^2\to\mathbb{R}$. The **relaxation** of $J$ on [[AG-Class-A|$\mathcal A$]] is
$$J_{\mathrm{rel}}[\psi]:=\inf\Bigl\{\liminf_{k\to\infty}J[\psi_k]:\ \psi_k\in\mathcal A,\ \psi_k\to\psi\text{ in }W^{1,1}(\Omega)\Bigr\}\in[0,\infty],$$
the infimum over sequences, with convergence as in [[AG-W11-Convergence]], and the $\liminf$ taken in $[0,\infty]$ of the values $J[\psi_k]\ge0$. The infimum over an empty set is $+\infty$.

It is defined for every function $\psi$. If there is no sequence in $\mathcal A$ that converges to $\psi$, which includes every $\psi\notin W^{1,1}(\Omega)$, the value is $+\infty$ because the infimum over an empty set is $\top$ in Lean.

## Why it matters

It is the left side of [[AG-Relaxation-Identity]], which identifies it with [[AG-Extended-Energy-B]].

## Fidelity

Equation `eq:J_rel_definition`, line 1665, with the convention $\inf\varnothing=+\infty$ that the paper states. The values of $J$ are the real numbers $J[\psi_k]=\pi^{-1}\int|TD^2\psi_k|\ge0$ converted to $[0,\infty]$; the value $0$ of [[AG-Class-A]]'s energy outside $\mathcal A$ is not reached, since each $\psi_k\in\mathcal A$. The sequences are indexed by $\mathbb{N}$ and subsequences need no separate treatment, since the infimum is over all sequences.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.relaxEnergy`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.relaxEnergy (Ω : Set (ℝ × ℝ)) (ψb ψ : ℝ × ℝ → ℝ) : ENNReal
```

## Lean dependencies

None with notes.
<!-- generated:end -->
