---
type: "theorem"
title: "The relaxation identity (Theorem 5.6)"
summary: "$J_{\\mathrm{rel}}=\\overline{\\mathcal J}$ on $W^{1,1}$, and $\\inf_{\\mathcal B}\\mathcal J=\\inf_{\\mathcal A}J$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.relaxation_identity_min"]
challenge: "Challenges.Papers.AshrafyanGomes2026.MainTheorems"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega\subseteq\mathbb{R}^2$ be open and $\psi_b$ a lifting.

1. For every $\psi\in$ [[AG-W11|$W^{1,1}(\Omega)$]], $J_{\mathrm{rel}}[\psi]=\overline{\mathcal J}[\psi]$ in $[0,\infty]$, with the [[AG-Relaxation-Energy|relaxation]] and the [[AG-Extended-Energy-B|extension]] of [[AG-Class-B|$\mathcal J$]].
2. $\inf_{\psi\in\mathcal B}\mathcal J[\psi]=\inf_{\psi\in\mathcal A}J[\psi]$ in $[0,\infty]$, with the energy of [[AG-Class-A]] converted to $[0,\infty]$ by $\mathrm{ofReal}$ and the infimum over an empty set equal to $+\infty$.

## Why it matters

It says that $\mathcal J$ on $\mathcal B$ is the relaxation of $J$ on $\mathcal A$, so the relaxed problem of [[AG-Relaxed-Existence]] has the same value as the original one. The dual characterization is [[AG-Dense-Duality]].

## Proof idea

The upper bound $J_{\mathrm{rel}}\le\overline{\mathcal J}$ is [[AG-Strict-Recovery]]. The lower bound is [[AG-Relaxed-Closedness]]: a sequence in $\mathcal A\subseteq\mathcal B$ converging to $\psi$ with bounded energy has $\psi\in\mathcal B$ and $\mathcal J[\psi]\le\liminf J[\psi_k]$. Item 2 follows by taking the infimum of the identity over $\psi$, using $J=\mathcal J$ on $\mathcal A$ ([[AG-Energy-Reading]]).

## Fidelity

Theorem 5.6, `thm:relaxed_dense_relaxation_identity`, lines 1692–1783; equations `eq:relaxation_identity_pointwise` and `eq:relaxed_min_equals_unrelaxed_inf`.

- **Stronger.** Both targets are for any open $\Omega$ and any $\psi_b$, with no A2 or A3, since their proofs use only [[AG-Strict-Recovery]] and [[AG-Relaxed-Closedness]].
- **Infimum and attainment.** The paper writes $\min_{\mathcal B}\mathcal J=\inf_{\mathcal A}J$. The Lean target states the equality of the infima; that the minimum on $\mathcal B$ is attained is Theorem 5.4 ([[AG-Relaxed-Existence]]) and is not repeated.
- **Values.** The equalities are in $[0,\infty]$; the Lean value $\inf\varnothing=\top$ makes both sides $\top$ if $\mathcal A=\emptyset$. The relaxation of [[AG-Relaxation-Energy]] has the norm of [[AG-W11-Convergence]].

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.MainTheorems`

**Lean:** `CrowdCollision.relaxation_identity_min`, in `Papers.AshrafyanGomes2026.Headline`

```lean
CrowdCollision.relaxation_identity_min {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (ψb : ℝ × ℝ → ℝ) :
  (∀ (ψ : ℝ × ℝ → ℝ),
      CrowdCollision.MemW11 Ω ψ →
        CrowdCollision.relaxEnergy Ω ψb ψ = CrowdCollision.extEnergyB Ω ψb ψ) ∧
    ⨅ ψ ∈ CrowdCollision.classB Ω ψb, CrowdCollision.energyB Ω ψ =
      ⨅ ψ ∈ CrowdCollision.classA Ω ψb, ENNReal.ofReal (CrowdCollision.energyA Ω ψ)
```

**Proof record:** [[AG-Relaxation-Identity.proof]]

## Lean dependencies

- [[AG-Class-A]]
- [[AG-Class-B]]
- [[AG-Extended-Energy-B]]
- [[AG-Relaxation-Energy]]
- [[AG-W11]]
<!-- generated:end -->
