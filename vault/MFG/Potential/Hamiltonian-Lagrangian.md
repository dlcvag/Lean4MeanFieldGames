---
type: "definition"
title: "Lagrangian of a Hamiltonian"
summary: "The Fenchel conjugate L(v) = sup over p of ⟨v, p⟩ − H(p) of a real Hamiltonian H on a real inner product space, with values in the extended reals."
tags: ["mfg", "potential", "convex-analysis"]
aliases: []
lean: ["MFG.Potential.hamiltonianLagrangian"]
sources: ["gomesTimeDependentFirstOrder2024"]
authored_by: ["claude"]
---

## Statement

Let $E$ be a real inner product space and let $H : E \to \mathbb{R}$. The **Lagrangian** of $H$ is the function $L : E \to \overline{\mathbb{R}}$ given by
$$
L(v) := \sup_{p \in E} \bigl( \langle v, p \rangle - H(p) \bigr),
$$
the [[Fenchel-Conjugate|Fenchel conjugate]] of $H$, regarded as an extended-real function, evaluated at the continuous linear functional $p \mapsto \langle v, p \rangle$.

This is the positive conjugate $H^*$. It is not the Lagrangian of the cited paper, which is $v\mapsto H^*(-v)$; the two agree when $H$ is even. The [[Potential-Perspective-Functional|perspective]] evaluates this function at $-w/m$, so the action $m\,H^*(-w/m)$ it builds is the paper's $m\,L(w/m)$.

## Why it matters

The Lagrangian is the running cost in the variational formulation of a mean-field game whose Hamiltonian is $H$, and its [[Potential-Perspective-Functional|perspective]] is the cost of a density moving with a given flux.

## Proof idea

This is a definition.

## Fidelity

Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions*, ESAIM: COCV 32 (2026), §2.2, pp. 6–7, define $H^*(x,p^*)=\sup_p\{p\cdot p^*-H(x,p)\}$ and the Lagrangian $L(x,p^*)=H^*(x,-p^*)$, with a minus sign (line 460 of the source). This definition is $H^*$, without the sign, and the sign is applied in [[Potential-Perspective-Functional]]. An earlier version of this note called it the paper's Lagrangian; Codex's audit of 30 November 2026 found the sign difference, with the example $H(p)=(p-1)^2/2$, for which $H^*(1)=3/2$ while $L(1)=-1/2$. The Lean definition identifies $E$ with its dual through the inner product, so that the conjugate on the dual is evaluated at the functional of $v$. The supremum may be $+\infty$. The definition was moved unchanged from `MFG.Potential.Defect` to `MFG.Spec.Potential.Basic` on 23 November 2026.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.Potential.hamiltonianLagrangian`, in `MFG.Spec.Potential.Basic`

```lean
MFG.Potential.hamiltonianLagrangian.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (H : E → ℝ) (v : E) : EReal
```

## Lean dependencies

None with notes.
<!-- generated:end -->
