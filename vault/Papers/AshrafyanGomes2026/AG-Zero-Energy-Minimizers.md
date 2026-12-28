---
type: "theorem"
title: "Zero-energy minimizers (Corollary 6.2)"
summary: "For a polynomial lifting the minimum of both energies is zero, and the minimizers are exactly the lifting plus the zero-trace kernel; off disks the lifting is the unique one, and on a disk the minimizers are $q+tq_0$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.zeroCollision_minimizers"]
challenge: "Challenges.Papers.AshrafyanGomes2026.MainTheorems"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega\subseteq\mathbb{R}^2$ be open, bounded and connected, with $\partial\Omega\subseteq\overline{\operatorname{int}(\Omega^c)}$, and let $q=$ [[AG-Kernel-Polynomial|$\frac\alpha2(x^2+y^2)+\beta x+\gamma y+\delta$]] be the lifting $\psi_b=q$.

**(i) Minimum and minimizers.** $q\in\mathcal A$ and $\mathcal B$ with $J[q]=\mathcal J[q]=0$; $J\ge0$ on $\mathcal A$; for $\psi\in\mathcal A$ (resp. $\mathcal B$), $J[\psi]=0$ (resp. $\mathcal J[\psi]=0$) iff $\psi-q\in\mathcal K_0(\Omega)$; and every $\psi$ with $\psi-q\in\mathcal K_0(\Omega)$ is in $\mathcal A$. Thus the minimum on each class is $0$ and the minimizers are exactly $q+\mathcal K_0$ ([[AG-Class-A]], [[AG-Class-B]], [[AG-Zero-Trace-Kernel]]).

**(ii) Not a disk.** If $\Omega$ is not a [[AG-Euclidean-Disk|disk]] $B_R(c)$ with $R>0$, then in both classes the minimizers are exactly the $\psi$ with $\psi=q$ a.e.

**(iii) Disk.** If $\Omega=B_R(c)$ with $R>0$, then in both classes the minimizers are exactly the $\psi$ that equal $q+t\,q_0$ a.e. on $\Omega$ for some $t\in\mathbb{R}$ ([[AG-Disk-Generator]]).

## Why it matters

It characterizes when the collision energy can be made zero (flows that are rigid rotations plus a vortex of constant vorticity), and shows the non-uniqueness of minimizers on a disk, in contrast with the strict example of [[AG-Disk-Saddle]].

## Proof idea

As in the paper (l. 2361–2368): both minima are $0$ since $TD^2q=0$ ([[AG-Kernel-Lemma]] direction, polynomials have zero $TD^2$) and the energies are nonnegative; a function of either class is a minimizer iff $TD^2\psi=0$, iff $\psi-q\in\mathcal K_0$, and such functions are in $\mathcal A$ (their $TD^2$ has density $0$). [[AG-Kernel-Geometry]] then gives the two cases.

## Fidelity

Corollary 6.2, `cor:zero_collision_minimizers` (l. 2343–2370).

- **Hypotheses.** The paper has $\Omega$ bounded, simply connected and Lipschitz. Part (i) holds on any bounded open $\Omega$; (ii) assumes connected plus `hext` as in [[AG-Kernel-Geometry]] (CONVENTIONS and FINDINGS, Corollary 6.2); (iii) needs neither since the disk is explicit.
- **"Minimum".** Stated as characterizations ($0\le$ energy, attained at $q$, minimizers exactly $q+\mathcal K_0$), which implies the paper's equalities of the minima. Minimizers are "zero energy", which is the same since both minima are $0$ (CONVENTIONS).
- **Equality.** Functions are compared a.e. in (ii) and (iii).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.MainTheorems`

**Lean:** `CrowdCollision.zeroCollision_minimizers`, in `Papers.AshrafyanGomes2026.Headline`

```lean
CrowdCollision.zeroCollision_minimizers {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
  (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω) (hext : frontier Ω ⊆ closure (interior Ωᶜ))
  (α β γ δ : ℝ) :
  ((CrowdCollision.kernelPoly α β γ δ ∈
          CrowdCollision.classA Ω (CrowdCollision.kernelPoly α β γ δ) ∧
        CrowdCollision.energyA Ω (CrowdCollision.kernelPoly α β γ δ) = 0 ∧
          CrowdCollision.kernelPoly α β γ δ ∈
              CrowdCollision.classB Ω (CrowdCollision.kernelPoly α β γ δ) ∧
            CrowdCollision.energyB Ω (CrowdCollision.kernelPoly α β γ δ) = 0) ∧
      (∀ ψ ∈ CrowdCollision.classA Ω (CrowdCollision.kernelPoly α β γ δ),
          0 ≤ CrowdCollision.energyA Ω ψ) ∧
        (∀ ψ ∈ CrowdCollision.classA Ω (CrowdCollision.kernelPoly α β γ δ),
            CrowdCollision.energyA Ω ψ = 0 ↔
              (fun p => ψ p - CrowdCollision.kernelPoly α β γ δ p) ∈
                CrowdCollision.zeroTraceKernel Ω) ∧
          (∀ ψ ∈ CrowdCollision.classB Ω (CrowdCollision.kernelPoly α β γ δ),
              CrowdCollision.energyB Ω ψ = 0 ↔
                (fun p => ψ p - CrowdCollision.kernelPoly α β γ δ p) ∈
                  CrowdCollision.zeroTraceKernel Ω) ∧
            ∀ (ψ : ℝ × ℝ → ℝ),
              (fun p => ψ p - CrowdCollision.kernelPoly α β γ δ p) ∈
                  CrowdCollision.zeroTraceKernel Ω →
                ψ ∈ CrowdCollision.classA Ω (CrowdCollision.kernelPoly α β γ δ)) ∧
    ((∀ (c : ℝ × ℝ) (R : ℝ), 0 < R → Ω ≠ CrowdCollision.euclDisk c R) →
        (∀ ψ ∈ CrowdCollision.classA Ω (CrowdCollision.kernelPoly α β γ δ),
            CrowdCollision.energyA Ω ψ = 0 ↔
              ψ =ᵐ[MeasureTheory.volume.restrict Ω] CrowdCollision.kernelPoly α β γ δ) ∧
          ∀ ψ ∈ CrowdCollision.classB Ω (CrowdCollision.kernelPoly α β γ δ),
            CrowdCollision.energyB Ω ψ = 0 ↔
              ψ =ᵐ[MeasureTheory.volume.restrict Ω] CrowdCollision.kernelPoly α β γ δ) ∧
      ∀ (c : ℝ × ℝ) (R : ℝ),
        0 < R →
          Ω = CrowdCollision.euclDisk c R →
            (∀ ψ ∈ CrowdCollision.classA Ω (CrowdCollision.kernelPoly α β γ δ),
                CrowdCollision.energyA Ω ψ = 0 ↔
                  ∃ t,
                    ψ =ᵐ[MeasureTheory.volume.restrict Ω] fun p =>
                      CrowdCollision.kernelPoly α β γ δ p +
                        t * CrowdCollision.diskGenerator c R p) ∧
              ∀ ψ ∈ CrowdCollision.classB Ω (CrowdCollision.kernelPoly α β γ δ),
                CrowdCollision.energyB Ω ψ = 0 ↔
                  ∃ t,
                    ψ =ᵐ[MeasureTheory.volume.restrict Ω] fun p =>
                      CrowdCollision.kernelPoly α β γ δ p + t * CrowdCollision.diskGenerator c R p
```

**Proof record:** [[AG-Zero-Energy-Minimizers.proof]]

## Lean dependencies

- [[AG-Class-A]]
- [[AG-Class-B]]
- [[AG-Disk-Generator]]
- [[AG-Euclidean-Disk]]
- [[AG-Kernel-Polynomial]]
- [[AG-Zero-Trace-Kernel]]
<!-- generated:end -->
