---
type: "theorem"
title: "Compactness of relaxed energy sublevels (Corollary 5.3)"
summary: "The normalized sublevels $\\widehat{\\mathcal B}_M$ are compact in $W^{1,1}$; on a disk every nonempty $\\mathcal B_M$ is unbounded."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.relaxed_sublevels"]
challenge: "Challenges.Papers.AshrafyanGomes2026.Supplementary"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $(\Omega,\psi_b)$ satisfy the [[AG-Dense-Assumptions|dense assumptions]] and $M\in[0,\infty)$. Put $\mathcal B_M=\{\psi\in\mathcal B:\mathcal J[\psi]\le M\}$ and $\widehat{\mathcal B}_M=\{\psi\in\mathcal B_M:P_0\psi=0\}$, with [[AG-Class-B]] and [[AG-Kernel-Projection]]. Then:

1. Every sequence in $\widehat{\mathcal B}_M$ has a subsequence converging in $W^{1,1}(\Omega)$ ([[AG-W11-Convergence]]) to an element of $\widehat{\mathcal B}_M$; that is, $\widehat{\mathcal B}_M$ is sequentially compact.
2. If $\Omega$ is a disk of positive radius ([[AG-Euclidean-Disk]]), then for every $\psi\in\mathcal B_M$ and every $C\in\mathbb{R}$ there is $\chi\in\mathcal B_M$ with $\int_\Omega|\chi|>C$: a nonempty $\mathcal B_M$ is unbounded in $L^1(\Omega)$, hence in $W^{1,1}(\Omega)$.

Off disks $P_0=0$, so $\widehat{\mathcal B}_M=\mathcal B_M$.

## Why it matters

It shows that the sublevels are compact exactly after the normalization removes the kernel direction of the disk ([[AG-Disk-Coercivity-Failure]], [[AG-Normalization-Invariance]]), and gives [[AG-Relaxed-Existence]].

## Proof idea

Item 1 is [[AG-Relaxed-Compactness]] together with the lower semicontinuity of [[AG-Relaxed-Closedness]] and that $P_0$ vanishes on the limit. For item 2, $\psi+nq_0$ is in $\mathcal B_M$ for all $n$ with the same $\mathcal J$ since $q_0\in\mathcal K_0$ ([[AG-Kernel-Geometry]]), and $\int|\psi+nq_0|\to\infty$.

## Fidelity

Corollary 5.3, `cor:relaxed_sublevels`, lines 1310–1354.

- **Unboundedness.** The Lean states unboundedness in $L^1$, which implies it in $W^{1,1}$ (the same strengthening as [[AG-Disk-Coercivity-Failure]]).
- **Disks.** "If $\Omega$ is a disk" is the open Euclidean disk with $R>0$. "Not a disk" gives $\widehat{\mathcal B}_M=\mathcal B_M$, which holds by the definition of $P_0$ and is not a separate statement.
- **Sublevel level.** $M$ is a finite extended nonnegative real, $M<\infty$, as in the paper's $M\ge0$. An infinite level is excluded: $\widehat{\mathcal B}_\infty$ is not compact.
- **Compactness** is sequential compactness in the norm topology, equivalent in a metric space.
- **Dependence.** Depends on [[AG-Relaxed-Compactness]], and so on [[AG-Coercivity]] and the library's BD compact embedding.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary`

**Lean:** `CrowdCollision.relaxed_sublevels`, in `Papers.AshrafyanGomes2026.RelaxedSublevels`

```lean
CrowdCollision.relaxed_sublevels {Ω : Set (ℝ × ℝ)} {ψb : ℝ × ℝ → ℝ}
  (hA : CrowdCollision.DenseAssumptions Ω ψb) (M : ENNReal) (hM : M < ⊤) :
  (∀ (ψs : ℕ → ℝ × ℝ → ℝ),
      (∀ (n : ℕ),
          ψs n ∈ CrowdCollision.classB Ω ψb ∧
            CrowdCollision.energyB Ω (ψs n) ≤ M ∧ CrowdCollision.kernelProj Ω (ψs n) = 0) →
        ∃ φ,
          StrictMono φ ∧
            ∃ ψ ∈ CrowdCollision.classB Ω ψb,
              CrowdCollision.energyB Ω ψ ≤ M ∧
                CrowdCollision.kernelProj Ω ψ = 0 ∧
                  CrowdCollision.TendstoW11 Ω (fun n => ψs (φ n)) ψ) ∧
    ((∃ c R, 0 < R ∧ Ω = CrowdCollision.euclDisk c R) →
      ∀ ψ ∈ CrowdCollision.classB Ω ψb,
        CrowdCollision.energyB Ω ψ ≤ M →
          ∀ (C : ℝ),
            ∃ χ ∈ CrowdCollision.classB Ω ψb,
              CrowdCollision.energyB Ω χ ≤ M ∧ C < ∫ (p : ℝ × ℝ) in Ω, |χ p|)
```

**Proof record:** [[AG-Relaxed-Sublevels.proof]]

## Lean dependencies

- [[AG-Class-B]]
- [[AG-Dense-Assumptions]]
- [[AG-Euclidean-Disk]]
- [[AG-Kernel-Projection]]
- [[AG-W11-Convergence]]
<!-- generated:end -->
