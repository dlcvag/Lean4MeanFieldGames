---
type: "definition"
title: "Extension of a function from the half-line"
summary: "A real function F on ℝ, read on [0, ∞) and extended by +∞ on (−∞, 0), as an extended-real function."
tags: ["mfg", "potential", "convex-analysis"]
aliases: []
lean: ["MFG.Potential.halfLineExtend"]
sources: ["gomesTimeDependentFirstOrder2024"]
authored_by: ["claude"]
---

## Statement

Let $F : \mathbb{R} \to \mathbb{R}$. Its **extension from the half-line** is the function $\tilde{F} : \mathbb{R} \to \overline{\mathbb{R}}$ given by
$$
\tilde{F}(m) := \begin{cases} F(m) & \text{if } m \ge 0, \\ +\infty & \text{if } m < 0. \end{cases}
$$

## Why it matters

The [[Fenchel-Conjugate|Fenchel conjugate]] of $\tilde{F}$ is the one-sided supremum $\tilde{F}^*(\alpha) = \sup_{m \ge 0} (\alpha m - F(m))$, which is the conjugate of a coupling primitive on densities $m \ge 0$ in variational mean-field games ([[Coupling-Fenchel-Defect-and-Vacuum-Complementarity]]).

## Proof idea

This is a definition.

## Fidelity

Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions*, ESAIM: COCV 32 (2026), §2.2, eq. (2.9), p. 6, write the one-sided supremum directly. The Lean definition extends $F$ by $+\infty$ so that the general Fenchel conjugate on $\mathbb{R}$ gives that supremum. The values of $F$ on $(-\infty, 0)$ are ignored. The definition was moved unchanged from `MFG.Potential.Defect` to `MFG.Spec.Potential.Basic` on 23 November 2026.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.Potential.halfLineExtend`, in `MFG.Spec.Potential.Basic`

```lean
MFG.Potential.halfLineExtend (F : ℝ → ℝ) (m : ℝ) : EReal
```

## Lean dependencies

None with notes.
<!-- generated:end -->
