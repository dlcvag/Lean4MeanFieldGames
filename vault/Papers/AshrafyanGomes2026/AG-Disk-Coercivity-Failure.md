---
type: "theorem"
title: "Failure of coercivity on a disk (Example 4.3)"
summary: "On a disk, adding multiples of $q_0$ keeps the trace and the energy but sends the $L^1$ norm to infinity."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.disk_coercivity_failure"]
challenge: "Challenges.Papers.AshrafyanGomes2026.Supplementary"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega=B_R(c)$ ([[AG-Euclidean-Disk]]) and $\psi_b\in$ [[AG-W11|$W^{1,1}(\Omega)$]] with $TD^2\psi_b\in L^1$ ([[AG-TD2-Density]]). Set $\psi_n=\psi_b+n\,q_0$ ([[AG-Disk-Generator]]). Then for every $n\in\mathbb{N}$, $\psi_n$ is in [[AG-Class-A|$\mathcal A$]] (with lifting $\psi_b$) and $J[\psi_n]=J[\psi_b]$, and $\int_\Omega|\psi_n|\to\infty$ as $n\to\infty$.

## Why it matters

It shows that the energy does not control the $W^{1,1}$ norm even with the trace fixed, which is why the normalization of [[AG-Normalization-Invariance]] is needed for compactness.

## Proof idea

$q_0\in\mathcal K_0(B_R(c))$ ([[AG-Kernel-Geometry]]), so adding $nq_0$ keeps $W^{1,1}$, the trace ($\psi_n-\psi_b=nq_0\in W^{1,1}_0$) and the density of $TD^2$. For the norm, $\int|\psi_b+nq_0|\ge n\int|q_0|-\int|\psi_b|\to\infty$ since $\int|q_0|>0$.

## Fidelity

Example 4.3, `ex:dense_disk_kernel` (l. 926–942).

- **Stronger.** The paper says $\|\psi_n\|_{W^{1,1}}\to\infty$; the Lean proves the $L^1$ norm tends to infinity, which implies it (CONVENTIONS, "Section 4.3").
- **Hypothesis.** $\psi_b\in W^{1,1}$ and $TD^2\psi_b\in L^1$ (Assumption A3 for the lifting) are assumed directly on the lifting; A2 and the flux are not mentioned.
- **Class.** Membership of $\psi_n$ in $\mathcal A$ and equality of energies are in the Lean statement; the paper says them in words.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary`

**Lean:** `CrowdCollision.disk_coercivity_failure`, in `Papers.AshrafyanGomes2026.Normalization`

```lean
CrowdCollision.disk_coercivity_failure (c : ℝ × ℝ) {R : ℝ} (hR : 0 < R) {ψb : ℝ × ℝ → ℝ}
  (hψb : CrowdCollision.MemW11 (CrowdCollision.euclDisk c R) ψb)
  (hTD : ∃ g₁ g₂, CrowdCollision.HasTD2Density (CrowdCollision.euclDisk c R) ψb g₁ g₂) :
  (∀ (n : ℕ),
      (fun p => ψb p + ↑n * CrowdCollision.diskGenerator c R p) ∈
          CrowdCollision.classA (CrowdCollision.euclDisk c R) ψb ∧
        (CrowdCollision.energyA (CrowdCollision.euclDisk c R) fun p =>
            ψb p + ↑n * CrowdCollision.diskGenerator c R p) =
          CrowdCollision.energyA (CrowdCollision.euclDisk c R) ψb) ∧
    Filter.Tendsto
      (fun n =>
        ∫ (p : ℝ × ℝ) in CrowdCollision.euclDisk c R,
          |ψb p + ↑n * CrowdCollision.diskGenerator c R p|)
      Filter.atTop Filter.atTop
```

**Proof record:** [[AG-Disk-Coercivity-Failure.proof]]

## Lean dependencies

- [[AG-Class-A]]
- [[AG-Disk-Generator]]
- [[AG-Euclidean-Disk]]
- [[AG-TD2-Density]]
- [[AG-W11]]
<!-- generated:end -->
