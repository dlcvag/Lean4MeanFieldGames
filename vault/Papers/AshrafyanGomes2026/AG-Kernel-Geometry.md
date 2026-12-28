---
type: "theorem"
title: "Geometry of the zero-trace kernel (Proposition 4.2)"
summary: "The zero-trace kernel is trivial unless the domain is a disk, and on the disk it is spanned by $q_0$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.zeroTraceKernel_geometry"]
challenge: "Challenges.Papers.AshrafyanGomes2026.MainTheorems"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega\subseteq\mathbb{R}^2$ be open, bounded and connected, with $\partial\Omega\subseteq\overline{\operatorname{int}(\Omega^c)}$ (every boundary point is a limit of interior points of the complement), and let $\mathcal K_0(\Omega)$ be its [[AG-Zero-Trace-Kernel|zero-trace kernel]].

**(i) Off disks.** If $\Omega$ is not a [[AG-Euclidean-Disk|disk]] $B_R(c)$ with $R>0$, every $q\in\mathcal K_0(\Omega)$ vanishes almost everywhere on $\Omega$.

**(ii) On a disk.** If $\Omega=B_R(c)$ with $R>0$, a function $q$ is in $\mathcal K_0(\Omega)$ if and only if there is $t\in\mathbb{R}$ with $q=t\,q_0$ almost everywhere on $\Omega$, where $q_0$ is the [[AG-Disk-Generator|generator]] of $B_R(c)$.

## Why it matters

It is the geometric input for the existence of several minimizers on a disk and uniqueness elsewhere ([[AG-Zero-Energy-Minimizers]]), for the lack of coercivity on a disk ([[AG-Disk-Coercivity-Failure]]) and for the normalization ([[AG-Normalization-Invariance]]).

## Proof idea

By [[AG-Kernel-Lemma]] an element of $\mathcal K_0$ is a kernel polynomial. It vanishes on $\partial\Omega$ (a $W^{1,1}_0$ function, where the paper says "continuity and the zero trace"; here it is proved directly: $\int_\Omega\partial_i(P\psi)=0$ for every $\psi\in C_c^\infty(\mathbb{R}^2)$, so near a boundary point with $P\neq0$ the indicator $1_\Omega$ has zero weak gradient and is a.e. constant there, contradicting that the boundary point is a limit of exterior points). An affine polynomial with zero boundary values vanishes (maximum principle, elementary: a polynomial with $\alpha\ge0$ and $(\alpha,\beta,\gamma)\neq0$ has no local maximum). If $\alpha\neq0$, completing the square shows $\partial\Omega$ lies in a circle $\partial B$; the maximum principle gives $\Omega\subseteq B$ and, since the convex $B$ does not meet $\partial\Omega$ and meets $\Omega$, $B\subseteq\Omega$, so $\Omega$ is a disk. On a disk, $q_0\in W^{1,1}_0$ by the cut-offs $q_0\chi((n+1)q_0)$.

## Fidelity

Proposition 4.2, `prop:dense_kernel_geometry` (l. 844–901).

- **Lipschitz boundary replaced by `hext`.** The paper assumes $\Omega$ bounded, simply connected and Lipschitz. The Lean assumes bounded, open, connected and $\partial\Omega\subseteq\overline{\operatorname{int}(\Omega^c)}$, which every Lipschitz domain satisfies, so it is stronger (CONVENTIONS, "Lipschitz boundary in Proposition 4.2 and Corollary 6.2"). Without such a condition it is false: a punctured disk has $\mathcal K_0=\operatorname{span}\{q_0\}$, since points have zero $W^{1,1}$-capacity in the plane. Simple connectivity is not used.
- **$W^{1,1}_0$** is the closure of $C_c^\infty$ ([[AG-W110]]), and "vanishes on $\Gamma$" is proved without a trace operator (FINDINGS).
- **Maximum principle.** Elementary, not the strong maximum principle through $\Delta q_0=2$ (FINDINGS).
- **Form of the conclusion.** $\mathcal K_0=\{0\}$ is stated as equality a.e. to $0$, and $\mathcal K_0=\operatorname{span}\{q_0\}$ as a.e. equality on the disk, since the elements are functions, not classes.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.MainTheorems`

**Lean:** `CrowdCollision.zeroTraceKernel_geometry`, in `Papers.AshrafyanGomes2026.Headline`

```lean
CrowdCollision.zeroTraceKernel_geometry {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
  (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω) (hext : frontier Ω ⊆ closure (interior Ωᶜ)) :
  ((∀ (c : ℝ × ℝ) (R : ℝ), 0 < R → Ω ≠ CrowdCollision.euclDisk c R) →
      ∀ q ∈ CrowdCollision.zeroTraceKernel Ω, q =ᵐ[MeasureTheory.volume.restrict Ω] 0) ∧
    ∀ (c : ℝ × ℝ) (R : ℝ),
      0 < R →
        Ω = CrowdCollision.euclDisk c R →
          ∀ (q : ℝ × ℝ → ℝ),
            q ∈ CrowdCollision.zeroTraceKernel Ω ↔
              ∃ t,
                q =ᵐ[MeasureTheory.volume.restrict Ω] fun p =>
                  t * CrowdCollision.diskGenerator c R p
```

**Proof record:** [[AG-Kernel-Geometry.proof]]

## Lean dependencies

- [[AG-Disk-Generator]]
- [[AG-Euclidean-Disk]]
- [[AG-Zero-Trace-Kernel]]
<!-- generated:end -->
