---
type: "theorem"
title: "P$_0$ is a continuous linear projection onto the kernel (Proposition 4.4)"
summary: "On a bounded connected Lipschitz domain, $P_0$ is linear, maps into $\\mathcal K_0$, fixes $\\mathcal K_0$, and is bounded from $L^1$ to $W^{1,1}$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.kernelProj_isProjection"]
challenge: "Challenges.Papers.AshrafyanGomes2026.Supplementary"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega\subseteq\mathbb{R}^2$ be open, bounded and connected, with a [[AG-Lipschitz-Boundary|Lipschitz boundary]], let $P_0$ be the [[AG-Kernel-Projection|projection]] and $\mathcal K_0$ the [[AG-Zero-Trace-Kernel|zero-trace kernel]] of $\Omega$. Then:

1. **Linear.** For all $u,v$ integrable on $\Omega$ and all real $a,b$, $P_0(au+bv)=aP_0u+bP_0v$, as functions on $\mathbb{R}^2$.
2. **Into $\mathcal K_0$.** $P_0u\in\mathcal K_0$ for every function $u:\mathbb{R}^2\to\mathbb{R}$.
3. **A projection.** $P_0q=q$ almost everywhere in $\Omega$ for every $q\in\mathcal K_0$.
4. **Continuous.** There is $C>0$ such that for every $u$ integrable on $\Omega$ and every [[AG-Weak-Gradient|weak gradient]] $g=(g_1,g_2)$ of $P_0u$ that is integrable on $\Omega$,
$$\int_\Omega\bigl(|P_0u|+|g|\bigr)\le C\int_\Omega|u|,\qquad |g|=\sqrt{g_1^2+g_2^2}.$$

## Why it matters

It is the first assertion of Proposition 4.4, which the estimates of [[AG-Coercivity]] and the normalization $\hat\psi=\psi-P_0\psi$ of [[AG-Normalization-Invariance-Domains]] rest on: $P_0$ removes exactly the component of a stream function that the energy does not see.

## Proof idea

By the two cases of the definition. Off disks $P_0=0$ and $\mathcal K_0=\{0\}$ ([[AG-Kernel-Geometry]]), so the four items are immediate. On a disk $P_0u=a(u)\,q_0$ with $a(u)=\int_\Omega uq_0/\int_\Omega q_0^2$, which is linear in $u$; $q_0\in\mathcal K_0$, and every $q\in\mathcal K_0$ is $tq_0$ a.e., so $a(q)=t$. For item 4, $|q_0|\le R^2/2$ and $|Dq_0|\le R$ on the disk, so $|a(u)|\le\frac{R^2}{2\int q_0^2}\int|u|$ and the weak gradient of $P_0u$ is $a(u)Dq_0$ a.e.

## Fidelity

Proposition 4.4, `prop:dense_coercivity`, the sentence "Then $P_0:W^{1,1}(\Omega)\to\mathcal K_0$ is a continuous linear projection" (l. 961). The estimates of the proposition are in [[AG-Coercivity]].

- **Domain of $P_0$.** The paper takes $P_0$ on $W^{1,1}(\Omega)$. The Lean states linearity and the bound for $u$ integrable on $\Omega$, which contains $W^{1,1}(\Omega)$, and item 2 for every function, since $P_0u$ is a multiple of $q_0$ or $0$ whatever $u$ is (see [[AG-Kernel-Projection]]).
- **Continuity.** The paper's continuity is in the $W^{1,1}$ norm. Item 4 bounds the $W^{1,1}$ norm of $P_0u$ by the $L^1$ norm of $u$, which is at most its $W^{1,1}$ norm, so it implies the paper's claim. The norm is $\int|v|+\int|Dv|$ with the Euclidean $|Dv|$, for any integrable weak gradient, as in [[AG-Coercivity]]; $P_0u$ is a polynomial, so it has one, and weak gradients are unique a.e.
- **Projection.** "Projection onto $\mathcal K_0$" is read as items 2 and 3. Equality in item 3 is almost everywhere in $\Omega$, since elements of $\mathcal K_0$ are functions up to null sets and $P_0q$ depends on $q$ only through integrals over $\Omega$.
- **Hypotheses.** Bounded, connected, Lipschitz, as in the paper. Items 1, 2 and 4 use none of them beyond openness; item 3 uses them through Proposition 4.2.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary`

**Lean:** `CrowdCollision.kernelProj_isProjection`, in `Papers.AshrafyanGomes2026.KernelProjection`

```lean
CrowdCollision.kernelProj_isProjection {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
  (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω) (hL : CrowdCollision.HasLipschitzBoundary Ω) :
  (∀ (u v : ℝ × ℝ → ℝ),
      MeasureTheory.IntegrableOn u Ω MeasureTheory.volume →
        MeasureTheory.IntegrableOn v Ω MeasureTheory.volume →
          ∀ (a b : ℝ),
            (CrowdCollision.kernelProj Ω fun p => a * u p + b * v p) = fun p =>
              a * CrowdCollision.kernelProj Ω u p + b * CrowdCollision.kernelProj Ω v p) ∧
    (∀ (u : ℝ × ℝ → ℝ), CrowdCollision.kernelProj Ω u ∈ CrowdCollision.zeroTraceKernel Ω) ∧
      (∀ q ∈ CrowdCollision.zeroTraceKernel Ω,
          CrowdCollision.kernelProj Ω q =ᵐ[MeasureTheory.volume.restrict Ω] q) ∧
        ∃ C,
          0 < C ∧
            ∀ (u : ℝ × ℝ → ℝ),
              MeasureTheory.IntegrableOn u Ω MeasureTheory.volume →
                ∀ (g₁ g₂ : ℝ × ℝ → ℝ),
                  MeasureTheory.IntegrableOn g₁ Ω MeasureTheory.volume →
                    MeasureTheory.IntegrableOn g₂ Ω MeasureTheory.volume →
                      CrowdCollision.HasWeakGrad Ω (CrowdCollision.kernelProj Ω u) g₁ g₂ →
                        ∫ (p : ℝ × ℝ) in Ω,
                            |CrowdCollision.kernelProj Ω u p| + √(g₁ p ^ 2 + g₂ p ^ 2) ≤
                          C * ∫ (p : ℝ × ℝ) in Ω, |u p|
```

**Proof record:** [[AG-Kernel-Projection-Properties.proof]]

## Lean dependencies

- [[AG-Kernel-Projection]]
- [[AG-Lipschitz-Boundary]]
- [[AG-Weak-Gradient]]
- [[AG-Zero-Trace-Kernel]]
<!-- generated:end -->
