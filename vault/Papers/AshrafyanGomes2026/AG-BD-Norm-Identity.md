---
type: "theorem"
title: "The BD norm of D^$^\\perp$$\\psi$ (equation 4.12)"
summary: "For $\\psi\\in W^{1,1}$ the symmetric-gradient variation of $D^\\perp\\psi$ is $2^{-1/2}|TD^2\\psi|(\\Omega)$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.bdNorm_perpGrad"]
challenge: "Challenges.Papers.AshrafyanGomes2026.Supplementary"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega\subseteq\mathbb{R}^2$ be open, $\psi,g_1,g_2$ integrable on $\Omega$ and $(g_1,g_2)$ the [[AG-Weak-Gradient|weak gradient]] of $\psi$. Then for $D^\perp\psi=(g_2,-g_1)$:
$$|E(D^\perp\psi)|(\Omega)=\frac1{\sqrt2}\,|TD^2\psi|(\Omega),\qquad \|D^\perp\psi\|_{BD(\Omega)}=\|D\psi\|_{L^1(\Omega)}+\frac1{\sqrt2}|TD^2\psi|(\Omega),$$
in $[0,\infty]$, with [[AG-BD-Variation]], [[AG-BD-Norm]] and [[AG-TD2-Variation]], and $\|D\psi\|_{L^1}=\int_\Omega\sqrt{g_1^2+g_2^2}$. In particular $D^\perp\psi\in BD(\Omega)$ whenever $|TD^2\psi|(\Omega)< \infty$.

## Why it matters

It places the stream-function problem in $BD(\Omega)$, where compactness is available, and is the identity $J=\frac{\sqrt2}\pi\int|E(D^\perp\psi)|$ in measure form.

## Proof idea

For symmetric test fields $\Sigma$, the pairing $\langle E(D^\perp\psi),\Sigma\rangle$ equals the pairing $\langle TD^2\psi,\Phi\rangle$ with $\Phi_1=(\sigma_{11}-\sigma_{22})/2$ and $\Phi_2=-\sigma_{12}$ (the weak gradient moves the derivatives onto $\Sigma$, using the commutation of $\partial_x,\partial_y$ on test functions). If $|\Sigma|\le1$ then $\sqrt2\,\Phi$ has Euclidean norm at most $1$, which gives $|E(D^\perp\psi)|\le2^{-1/2}|TD^2\psi|$. Conversely, for $|\Phi|\le1$ the traceless field $\sigma_{11}=-\sigma_{22}=\Phi_1/\sqrt2$, $\sigma_{12}=-\Phi_2/\sqrt2$ has $|\Sigma|\le1$ and pairing $2^{-1/2}\langle TD^2\psi,\Phi\rangle$. The norm identity follows by adding the $L^1$ part (the pointwise form of this is the third identity of [[AG-Dense-Energy-Density]]).

## Fidelity

Equation (4.12), `eq:dense_BD_norm` (l. 919–928); BD as at l. 409–416.

- **Readings.** $|Ew|(\Omega)$ is the supremum over symmetric test fields with Frobenius norm at most one, in $[0,\infty]$ (CONVENTIONS, "`BD(Ω)`"), and $D^\perp\psi=(g_2,-g_1)$.
- **Statement in $[0,\infty]$.** Both sides are possibly infinite, which is stronger than the paper's, which assumes $TD^2\psi$ is a measure.
- **Hypothesis.** $\psi$ and the weak gradient are integrable on $\Omega$, not "$\psi\in W^{1,1}$" with a chosen gradient; the same.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary`

**Lean:** `CrowdCollision.bdNorm_perpGrad`, in `Papers.AshrafyanGomes2026.BDNorm`

```lean
CrowdCollision.bdNorm_perpGrad {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ g₁ g₂ : ℝ × ℝ → ℝ}
  (hψ : MeasureTheory.IntegrableOn ψ Ω MeasureTheory.volume)
  (hg₁ : MeasureTheory.IntegrableOn g₁ Ω MeasureTheory.volume)
  (hg₂ : MeasureTheory.IntegrableOn g₂ Ω MeasureTheory.volume)
  (hg : CrowdCollision.HasWeakGrad Ω ψ g₁ g₂) :
  (CrowdCollision.symGradVariation Ω g₂ fun p => -g₁ p) =
      ENNReal.ofReal (1 / √2) * CrowdCollision.TD2Variation Ω ψ ∧
    (CrowdCollision.bdNorm Ω g₂ fun p => -g₁ p) =
      ENNReal.ofReal (∫ (p : ℝ × ℝ) in Ω, √(g₁ p ^ 2 + g₂ p ^ 2)) +
        ENNReal.ofReal (1 / √2) * CrowdCollision.TD2Variation Ω ψ
```

**Proof record:** [[AG-BD-Norm-Identity.proof]]

## Lean dependencies

- [[AG-BD-Norm]]
- [[AG-BD-Variation]]
- [[AG-TD2-Variation]]
- [[AG-Weak-Gradient]]
<!-- generated:end -->
