---
type: "theorem"
title: "Invariance under the normalization on any domain (equation 4.16)"
summary: "On any set, subtracting $P_0\\psi$ keeps the trace, $TD^2\\psi$, the classes $\\mathcal A$, $\\mathcal B$ and their energies; off disks it changes nothing."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.normalization_invariance", "CrowdCollision.normalization_energy"]
challenge: "Challenges.Papers.AshrafyanGomes2026.Supplementary"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega\subseteq\mathbb{R}^2$, let $P_0$ be the [[AG-Kernel-Projection|projection]] of $\Omega$, and for $\psi:\mathbb{R}^2\to\mathbb{R}$ write $\hat\psi=\psi-P_0\psi$.

Let $\psi\in$ [[AG-W11|$W^{1,1}(\Omega)$]] and $\psi_b$ with $\psi-\psi_b\in$ [[AG-W110|$W^{1,1}_0(\Omega)$]]. Then:
- $\hat\psi-\psi_b\in W^{1,1}_0(\Omega)$;
- $\langle TD^2\hat\psi,\Phi\rangle=\langle TD^2\psi,\Phi\rangle$ for all [[AG-Test-Function|test functions]] $\Phi_1,\Phi_2$ on $\Omega$ ([[AG-TD2-Pairing]]);
- $P_0\hat\psi=0$;
- if $\Omega$ is not a [[AG-Euclidean-Disk|Euclidean disk]] of positive radius, then $\hat\psi=\psi$.

Moreover, if $\Omega$ is open, then for any $\psi,\psi_b$: if $\psi\in\mathcal A$ then $\hat\psi\in\mathcal A$ and $J[\hat\psi]=J[\psi]$; if $\psi\in\mathcal B$ then $\hat\psi\in\mathcal B$ and $\mathcal J[\hat\psi]=\mathcal J[\psi]$ ([[AG-Class-A]], [[AG-Class-B]]).

## Why it matters

It is equation (4.16) as the paper states it, for the projection of a general domain. Section 5 normalizes minimizing sequences with it ([[AG-Relaxed-Compactness]], [[AG-Relaxed-Sublevels]]). The statement on a disk alone is [[AG-Normalization-Invariance]].

## Proof idea

By the two cases of the definition of $P_0$. Off disks $P_0\psi=0$, so $\hat\psi=\psi$ and there is nothing to prove. On a disk $P_0$ is the disk projection and the claims are those of [[AG-Normalization-Invariance]].

## Fidelity

Equation (4.16), `eq:dense_normalization_invariance` (l. 1045–1052), with the two sentences after it: "if $\psi\in\mathcal A$, then $\hat\psi\in\mathcal A$ and $J[\hat\psi]=J[\psi]$" and "When $\Omega$ is not a disk, the normalization is the identity".

- **Domain.** The paper works on a bounded connected Lipschitz domain. The first theorem holds for every set $\Omega$ and the second for every open set, so neither boundedness, connectedness nor the Lipschitz boundary is assumed.
- **$TD^2\hat\psi=TD^2\psi$** is equality of the distributions, that is, of the pairings with all test fields.
- **Class $\mathcal B$.** The paper states the consequence for $\mathcal A$; the Lean adds the same for $\mathcal B$ and the relaxed energy, which Section 5 uses.
- **Boundary data.** $\psi_b$ is arbitrary; the paper's A3 is not needed.
- **$P_0\hat\psi=0$** and $\hat\psi=\psi$ are equalities of functions on $\mathbb{R}^2$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary`

**Lean:** `CrowdCollision.normalization_invariance`, in `Papers.AshrafyanGomes2026.KernelProjection`

```lean
CrowdCollision.normalization_invariance {Ω : Set (ℝ × ℝ)} {ψb ψ : ℝ × ℝ → ℝ}
  (hψ : CrowdCollision.MemW11 Ω ψ) (htr : CrowdCollision.MemW110 Ω fun p => ψ p - ψb p) :
  (CrowdCollision.MemW110 Ω fun p => ψ p - CrowdCollision.kernelProj Ω ψ p - ψb p) ∧
    (∀ (Φ₁ Φ₂ : ℝ × ℝ → ℝ),
        CrowdCollision.IsTestFn Ω Φ₁ →
          CrowdCollision.IsTestFn Ω Φ₂ →
            CrowdCollision.TD2Pairing Ω (fun p => ψ p - CrowdCollision.kernelProj Ω ψ p) Φ₁ Φ₂ =
              CrowdCollision.TD2Pairing Ω ψ Φ₁ Φ₂) ∧
      (CrowdCollision.kernelProj Ω fun p => ψ p - CrowdCollision.kernelProj Ω ψ p) = 0 ∧
        ((∀ (c : ℝ × ℝ) (R : ℝ), 0 < R → Ω ≠ CrowdCollision.euclDisk c R) →
          (fun p => ψ p - CrowdCollision.kernelProj Ω ψ p) = ψ)
```

**Proof record:** [[AG-Normalization-Invariance-Domains.proof]]

## Lean dependencies

- [[AG-Class-A]]
- [[AG-Class-B]]
- [[AG-Euclidean-Disk]]
- [[AG-Kernel-Projection]]
- [[AG-TD2-Pairing]]
- [[AG-Test-Function]]
- [[AG-W11]]
- [[AG-W110]]
<!-- generated:end -->
