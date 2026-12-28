---
type: "definition"
title: "Perspective of a Lagrangian"
summary: "The extended-real perspective Φ(m, w) = m L(−w/m) for m > 0, 0 at (0, 0), and +∞ otherwise, with the mean-field game sign convention for the flux."
tags: ["mfg", "potential", "convex-analysis"]
aliases: []
lean: ["MFG.Potential.perspective"]
sources: ["gomesTimeDependentFirstOrder2024"]
authored_by: ["claude"]
---

## Statement

Let $E$ be a real normed space and let $L : E \to \overline{\mathbb{R}}$ take values in the extended reals. The **perspective** of $L$ is the function $\Phi : \mathbb{R} \times E \to \overline{\mathbb{R}}$ defined by
$$
\Phi(m, w) := \begin{cases} m\, L(-m^{-1} w) & \text{if } m > 0, \\ 0 & \text{if } m = 0 \text{ and } w = 0, \\ +\infty & \text{otherwise}, \end{cases}
$$
where for $m > 0$ the product of the positive real $m$ with $L(-m^{-1} w) \in \overline{\mathbb{R}}$ is taken in $\overline{\mathbb{R}}$.

## Why it matters

In variational mean-field games, the cost of a density $m$ moving with momentum flux $w$ is the perspective of the Lagrangian. Its pointwise Fenchel–Young inequality with the Hamiltonian, and the case of equality, are [[Pointwise-Hamiltonian-Flux-Fenchel-Defect-Nonnegativity]] and [[Pointwise-Hamiltonian-Flux-Defect-Vanishing-Characterization]].

## Proof idea

This is a definition.

## Fidelity

Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions*, ESAIM: COCV 32 (2026), §2.2, Definition 2.4, p. 7, where $\Psi_H(m, w)$ is $m L_H(-w/m)$ on $\{m > 0\}$, $0$ on $\{m = 0, w = 0\}$ and $+\infty$ otherwise.

The sign convention $L(-w/m)$ is the paper's. The Lean definition is for an arbitrary extended-real $L$; the paper's $L_H$ is the Legendre transform of the Hamiltonian, which here is [[Hamiltonian-Lagrangian]]. The definition was moved unchanged from `MFG.Potential.Defect` to `MFG.Spec.Potential.Basic` on 23 November 2026.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.Potential.perspective`, in `MFG.Spec.Potential.Basic`

```lean
MFG.Potential.perspective.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : E → EReal) (m : ℝ) (w : E) : EReal
```

## Lean dependencies

None with notes.
<!-- generated:end -->
