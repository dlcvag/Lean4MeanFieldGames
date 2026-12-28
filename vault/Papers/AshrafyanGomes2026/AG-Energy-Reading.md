---
type: "theorem"
title: "Two readings of the relaxed energy (Section 5.1)"
summary: "On $\\mathcal A$ the relaxed energy equals the dense energy, and $|TD^2\\psi|(\\Omega)<\\infty$ iff a finite vector measure represents $TD^2\\psi$, uniquely."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.energyB_eq_energyA", "CrowdCollision.representsTD2_iff"]
challenge: "Challenges.Papers.AshrafyanGomes2026.Supplementary"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega\subseteq\mathbb{R}^2$ be open.

1. If $\psi\in$ [[AG-Class-A|$\mathcal A$]] (with any lifting $\psi_b$), then $\mathcal J[\psi]=J[\psi]$ in $[0,\infty]$, that is, the [[AG-Class-B|relaxed energy]] $\pi^{-1}|TD^2\psi|(\Omega)$ equals the energy $\pi^{-1}\int_\Omega|TD^2\psi|$ of [[AG-Class-A]].
2. If $\psi\in$ [[AG-W11|$W^{1,1}(\Omega)$]], then $|TD^2\psi|(\Omega)<\infty$ if and only if a vector measure [[AG-TD2-Measure|represents]] $TD^2\psi$ on $\Omega$; every representing measure $\mu$ has total variation $|\mu|(\mathbb{R}^2)=|TD^2\psi|(\Omega)$; and the representing measure is unique.

Here $|TD^2\psi|(\Omega)$ is the [[AG-TD2-Variation|total variation]] of the distribution, and the vector measures take values in the Euclidean [[AG-Plane|plane]].

## Why it matters

Item 2 justifies reading "$TD^2\psi\in\mathcal M(\Omega;\mathbb{R}^2)$" as a finite variation ([[AG-Class-B]], [[AG-TD2-Variation]]) and makes the weak-* convergence of [[AG-TD2-Weak-Star]] well defined. Item 1 shows that $\mathcal B$ contains $\mathcal A$ with the same energy, used in [[AG-Relaxation-Identity]].

## Proof idea

Item 1 is the duality of $L^1$ and $L^\infty$: the supremum of $\int g\cdot\Phi$ over test fields with $|\Phi|\le1$ is $\int|g|$ for $g\in L^1$. Item 2 is the Riesz representation theorem for the functional $\Phi\mapsto\langle TD^2\psi,\Phi\rangle$ on $C_c^\infty(\Omega;\mathbb{R}^2)$, extended by density to $C_0(\Omega;\mathbb{R}^2)$ when its norm is finite.

## Fidelity

Line 1160 for item 1, and the sentence after `eq:XT_definition` for item 2. The paper does not state either as a result. They record, as targets, the equivalences the notes use (CONVENTIONS, "`|TD²ψ|(Ω)`"). Item 1 holds for any open $\Omega$ and any $\psi_b$, since both sides are about $\psi$ only. In item 2 the representing measure lives on $\mathbb{R}^2$ with no mass outside $\Omega$, and its variation is Euclidean. $\psi\in W^{1,1}(\Omega)$ is used only for local integrability. The items are not paper theorems: they are the reading lemmas, so there is no deviation from a printed statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary`

**Lean:** `CrowdCollision.energyB_eq_energyA`, in `Papers.AshrafyanGomes2026.RelaxedEnergy`

```lean
CrowdCollision.energyB_eq_energyA {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ}
  (hψ : ψ ∈ CrowdCollision.classA Ω ψb) :
  CrowdCollision.energyB Ω ψ = ENNReal.ofReal (CrowdCollision.energyA Ω ψ)
```

**Proof record:** [[AG-Energy-Reading.proof]]

## Lean dependencies

- [[AG-Class-A]]
- [[AG-Class-B]]
- [[AG-Plane]]
- [[AG-TD2-Measure]]
- [[AG-TD2-Variation]]
- [[AG-W11]]
<!-- generated:end -->
