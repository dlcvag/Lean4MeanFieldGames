---
type: "theorem"
title: "The saddle problem on a disk has a minimizer (Section 6.4)"
summary: "The disk with the lifting $\\kappa xy$ satisfies A2–A3, $\\mathcal J$ attains its minimum on $\\mathcal B$, the minimum is at most $\\frac{53}{36}\\kappa R^2$, and $P_0\\psi_t=0$ for every competitor."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.diskSaddle_min_attained", "CrowdCollision.kernelProj_diskFamily"]
challenge: "Challenges.Papers.AshrafyanGomes2026.Supplementary"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\kappa>0$, $R>0$, $\Omega$ the [[AG-Saddle-Disk|disk]] $x^2+y^2\lt R^2$, and $\psi_b=\kappa xy$. Then:

1. $\Omega$ and $\psi_b$ satisfy the [[AG-Dense-Assumptions|Assumptions A2–A3]]: $\Omega$ is open, bounded, connected and simply connected with [[AG-Lipschitz-Boundary|Lipschitz boundary]], and $\psi_b\in\mathcal A$.
2. There is $\psi\in$ [[AG-Class-B|$\mathcal B$]] with $\mathcal J[\psi]\le\mathcal J[\chi]$ for every $\chi\in\mathcal B$, and $\mathcal J[\psi]\le\frac{53}{36}\kappa R^2$.
3. For every $\kappa,t\in\mathbb{R}$, the competitor $\psi_t=\kappa xy+t\,xy(R^2-x^2-y^2)$ has $P_0\psi_t=0$, for the [[AG-Kernel-Projection|projection]] $P_0$ of the disk.

## Why it matters

It is the sentence of Section 6.4 that the saddle problem has a minimum, $\min_{\mathcal B}\mathcal J=\inf_{\mathcal A}J\le\frac{53}{36}\kappa R^2$, with the minimum attained by Theorem 5.4, and the remark that the competitors lie in the normalized subspace $\ker P_0$. [[AG-Disk-Saddle]] states the bound for the infimum; this note adds that it is a minimum.

## Proof idea

The disk is the preimage of a Euclidean ball, so it is convex, hence connected and contractible, so simply connected; at each boundary point the circle chart of the annular sector's outer arc fits it, which gives a Lipschitz boundary; and $\kappa xy=\psi_0\in\mathcal A$ ([[AG-Disk-Saddle]]). [[AG-Relaxed-Existence]] then gives the minimizer, and comparison with $\psi_{t_c}\in\mathcal A\subset\mathcal B$ ([[AG-Class-Inclusion]]) the bound. For item 3, $\int_\Omega\psi_tq_0=0$ ([[AG-Disk-Saddle]]), and the generator chosen in the definition of $P_0$ is a multiple of $q_0$ a.e., since both span $\mathcal K_0$ ([[AG-Kernel-Geometry]]), so the coefficient of $P_0\psi_t$ is $0$.

## Fidelity

Section 6.4, `sec:disk_saddle`, lines 2598–2605 and 2607–2617.

- **Attainment.** The paper writes $\min_{\mathcal B}\mathcal J$ "by Theorem 5.6"; the minimum exists by Theorem 5.4, whose hypotheses A2–A3 the paper does not check on the disk. Item 1 checks them.
- **$P_0\psi_t=0$** is stated as the equality of functions $P_0\psi_t=0$, for the $P_0$ of [[AG-Kernel-Projection]]; the orthogonality $\int\psi_tq_0=0$ is in [[AG-Disk-Saddle]].
- **Value.** "The exact value is not determined by this comparison" (line 2606), so only the bound is stated.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary`

**Lean:** `CrowdCollision.diskSaddle_min_attained`, in `Papers.AshrafyanGomes2026.DiskSaddleMin`

```lean
CrowdCollision.diskSaddle_min_attained {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
  (CrowdCollision.DenseAssumptions (CrowdCollision.disk R) fun p => κ * p.1 * p.2) ∧
    ∃ ψ ∈ CrowdCollision.classB (CrowdCollision.disk R) fun p => κ * p.1 * p.2,
      (∀ χ ∈ CrowdCollision.classB (CrowdCollision.disk R) fun p => κ * p.1 * p.2,
          CrowdCollision.energyB (CrowdCollision.disk R) ψ ≤
            CrowdCollision.energyB (CrowdCollision.disk R) χ) ∧
        CrowdCollision.energyB (CrowdCollision.disk R) ψ ≤ ENNReal.ofReal (53 / 36 * κ * R ^ 2)
```

**Proof record:** [[AG-Disk-Saddle-Attained.proof]]

## Lean dependencies

- [[AG-Class-B]]
- [[AG-Dense-Assumptions]]
- [[AG-Kernel-Projection]]
- [[AG-Saddle-Disk]]
<!-- generated:end -->
