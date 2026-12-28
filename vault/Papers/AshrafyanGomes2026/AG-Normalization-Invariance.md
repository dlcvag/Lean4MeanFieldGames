---
type: "theorem"
title: "Invariance under the disk normalization (equation 4.16)"
summary: "Subtracting $P_0\\psi$ keeps the trace and $TD^2\\psi$, kills the $q_0$ component, and preserves the classes $\\mathcal A$, $\\mathcal B$ and their energies."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.diskNormalization_invariance", "CrowdCollision.diskNormalization_energy"]
challenge: "Challenges.Papers.AshrafyanGomes2026.Supplementary"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega=B_R(c)$ ([[AG-Euclidean-Disk]]), $R>0$, $\psi\in$ [[AG-W11|$W^{1,1}(\Omega)$]] and $\psi_b$ with $\psi-\psi_b\in W^{1,1}_0(\Omega)$, and $\hat\psi=\psi-P_0\psi$ ([[AG-Disk-Projection]]). Then:
- $\hat\psi-\psi_b\in$ [[AG-W110|$W^{1,1}_0$]];
- $\langle TD^2\hat\psi,\Phi\rangle=\langle TD^2\psi,\Phi\rangle$ for all [[AG-Test-Function|test functions]] $\Phi_1,\Phi_2$ ([[AG-TD2-Pairing]]);
- $P_0\hat\psi=0$.

Moreover, for any $\psi,\psi_b$: if $\psi\in\mathcal A$ then $\hat\psi\in\mathcal A$ and $J[\hat\psi]=J[\psi]$; if $\psi\in\mathcal B$ then $\hat\psi\in\mathcal B$ and $\mathcal J[\hat\psi]=\mathcal J[\psi]$ ([[AG-Class-A]], [[AG-Class-B]]).

## Why it matters

It is the normalization used for compactness in Proposition 5.2 and Corollary 5.3; here it is stated only on a disk, since off disks $P_0=0$.

## Proof idea

$P_0\psi$ is a multiple of $q_0\in\mathcal K_0$, so subtracting it preserves $W^{1,1}$, the trace and every pairing of $TD^2$, hence both classes and energies. $P_0\hat\psi=0$ since $\int(\psi-P_0\psi)q_0=0$ by definition of the coefficient.

## Fidelity

Equation (4.16), `eq:dense_normalization_invariance` (l. 1045–1052), and its consequence (l. 1056).

- **Disk only.** The paper defines $P_0$ on every domain; this note states it on a disk, where $P_0\ne0$ (CONVENTIONS, "Section 4.3"). The statement for the projection of any domain is [[AG-Normalization-Invariance-Domains]].
- **Class membership.** The consequence for $\mathcal A,\mathcal B$ and the energies is in the Lean, and is stated in the paper as a remark.
- **Boundary data.** $\psi_b$ is arbitrary in the first theorem; the paper's A3 is not needed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary`

**Lean:** `CrowdCollision.diskNormalization_invariance`, in `Papers.AshrafyanGomes2026.Normalization`

```lean
CrowdCollision.diskNormalization_invariance (c : ℝ × ℝ) {R : ℝ} (hR : 0 < R) {ψb ψ : ℝ × ℝ → ℝ}
  (hψ : CrowdCollision.MemW11 (CrowdCollision.euclDisk c R) ψ)
  (htr : CrowdCollision.MemW110 (CrowdCollision.euclDisk c R) fun p => ψ p - ψb p) :
  (CrowdCollision.MemW110 (CrowdCollision.euclDisk c R) fun p =>
      ψ p - CrowdCollision.diskProj c R ψ p - ψb p) ∧
    (∀ (Φ₁ Φ₂ : ℝ × ℝ → ℝ),
        CrowdCollision.IsTestFn (CrowdCollision.euclDisk c R) Φ₁ →
          CrowdCollision.IsTestFn (CrowdCollision.euclDisk c R) Φ₂ →
            CrowdCollision.TD2Pairing (CrowdCollision.euclDisk c R)
                (fun p => ψ p - CrowdCollision.diskProj c R ψ p) Φ₁ Φ₂ =
              CrowdCollision.TD2Pairing (CrowdCollision.euclDisk c R) ψ Φ₁ Φ₂) ∧
      (CrowdCollision.diskProj c R fun p => ψ p - CrowdCollision.diskProj c R ψ p) = 0
```

**Proof record:** [[AG-Normalization-Invariance.proof]]

## Lean dependencies

- [[AG-Class-A]]
- [[AG-Class-B]]
- [[AG-Disk-Projection]]
- [[AG-Euclidean-Disk]]
- [[AG-TD2-Pairing]]
- [[AG-Test-Function]]
- [[AG-W11]]
- [[AG-W110]]
<!-- generated:end -->
