---
type: "theorem"
title: "Interpretation of the disk normalization (Remark 4.5)"
summary: "$\\hat\\psi$ is the unique element of $\\psi+\\mathcal K_0$ orthogonal to $q_0$; $D^\\perp q_0$ is a rigid rotation."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.diskNormalization_unique", "CrowdCollision.perpGrad_diskGenerator"]
challenge: "Challenges.Papers.AshrafyanGomes2026.Supplementary"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega=B_R(c)$ ([[AG-Euclidean-Disk]]) and $\psi\in L^1(\Omega)$, $\hat\psi=\psi-P_0\psi$ ([[AG-Disk-Projection]]).
- $\int_\Omega\hat\psi\,q_0=0$, and $\hat\psi-\psi\in\mathcal K_0(\Omega)$ ([[AG-Zero-Trace-Kernel]]).
- If $k\in\mathcal K_0(\Omega)$ and $\int_\Omega(\psi+k)q_0=0$, then $\psi+k=\hat\psi$ almost everywhere.
- At every point, $D^\perp q_0=(\partial_yq_0,-\partial_xq_0)$ ([[AG-Partial-Derivatives]]) $=(y-c_2,-(x-c_1))$, a rigid rotation about the centre; $q_0$ is the [[AG-Disk-Generator|generator]].

## Why it matters

It explains what the normalization does: it removes a rotation tangent to the boundary and selects no physical flow.

## Proof idea

$\mathcal K_0=\operatorname{span}\{q_0\}$ ([[AG-Kernel-Geometry]]), so $k=tq_0$ and $\int(\psi+tq_0)q_0=0$ fixes $t=-\int\psi q_0/\int q_0^2$. The formula for $D^\perp q_0$ is a derivative of a quadratic.

## Fidelity

Remark 4.5, `rem:dense_normalization_interpretation` (l. 1054–1074).

- **Uniqueness a.e.** The paper's "unique" is equality a.e., since $\mathcal K_0$ elements are a.e. classes.
- **Integrability.** $\psi\in L^1(\Omega)$ is assumed; the paper assumes $\psi\in W^{1,1}$.
- The paper's "preserves the entire measure $TD^2\psi$" is [[AG-Normalization-Invariance]].

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary`

**Lean:** `CrowdCollision.diskNormalization_unique`, in `Papers.AshrafyanGomes2026.Normalization`

```lean
CrowdCollision.diskNormalization_unique (c : ℝ × ℝ) {R : ℝ} (hR : 0 < R) {ψ : ℝ × ℝ → ℝ}
  (hψ : MeasureTheory.IntegrableOn ψ (CrowdCollision.euclDisk c R) MeasureTheory.volume) :
  ∫ (p : ℝ × ℝ) in CrowdCollision.euclDisk c R,
        (ψ p - CrowdCollision.diskProj c R ψ p) * CrowdCollision.diskGenerator c R p =
      0 ∧
    (fun p => ψ p - CrowdCollision.diskProj c R ψ p - ψ p) ∈
        CrowdCollision.zeroTraceKernel (CrowdCollision.euclDisk c R) ∧
      ∀ k ∈ CrowdCollision.zeroTraceKernel (CrowdCollision.euclDisk c R),
        ∫ (p : ℝ × ℝ) in CrowdCollision.euclDisk c R,
              (ψ p + k p) * CrowdCollision.diskGenerator c R p =
            0 →
          (fun p => ψ p + k p) =ᵐ[MeasureTheory.volume.restrict (CrowdCollision.euclDisk c R)]
            fun p => ψ p - CrowdCollision.diskProj c R ψ p
```

**Proof record:** [[AG-Normalization-Interpretation.proof]]

## Lean dependencies

- [[AG-Disk-Generator]]
- [[AG-Disk-Projection]]
- [[AG-Euclidean-Disk]]
- [[AG-Partial-Derivatives]]
- [[AG-Zero-Trace-Kernel]]
<!-- generated:end -->
