---
type: "theorem"
title: "Coercivity of $TD^2$ modulo the kernel (Proposition 4.4)"
summary: "On a bounded connected Lipschitz domain, $P_0$ is a continuous linear projection onto $\\mathcal K_0$, $\\|u-P_0u\\|_{W^{1,1}}\\le C_0|TD^2u|(\\Omega)$ for zero-trace $u$, and $\\|\\psi-P_0\\psi\\|_{W^{1,1}}\\le C(1+|TD^2\\psi|(\\Omega))$ with the trace of $\\psi_b$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.dense_coercivity"]
challenge: "Challenges.Papers.AshrafyanGomes2026.MainTheorems"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega\subseteq\mathbb{R}^2$ be open, bounded and connected, with a [[AG-Lipschitz-Boundary|Lipschitz boundary]], let $P_0$ be the [[AG-Kernel-Projection|projection]] and $\mathcal K_0$ the [[AG-Zero-Trace-Kernel|zero-trace kernel]] of $\Omega$. Then:

1. **$P_0$ is a continuous linear projection onto $\mathcal K_0$.** For all $u,v$ integrable on $\Omega$ and all real $a,b$, $P_0(au+bv)=aP_0u+bP_0v$, as functions on $\mathbb{R}^2$; $P_0u\in\mathcal K_0$ for every function $u:\mathbb{R}^2\to\mathbb{R}$; $P_0q=q$ almost everywhere in $\Omega$ for every $q\in\mathcal K_0$; and there is $C>0$ such that for every $u$ integrable on $\Omega$ and every [[AG-Weak-Gradient|weak gradient]] $g=(g_1,g_2)$ of $P_0u$ that is integrable on $\Omega$,
$$\int_\Omega\bigl(|P_0u|+|g|\bigr)\le C\int_\Omega|u|.$$
2. **Zero trace.** There is $C_0>0$ such that for every $u\in$ [[AG-W110|$W^{1,1}_0(\Omega)$]] with $|TD^2u|(\Omega)<\infty$ ([[AG-TD2-Variation]]) and every integrable weak gradient $g$ of $u-P_0u$,
$$\int_\Omega\bigl(|u-P_0u|+|g|\bigr)\le C_0\,|TD^2u|(\Omega).$$
3. **Prescribed trace.** For every $\psi_b\in$ [[AG-W11|$W^{1,1}(\Omega)$]] with $TD^2\psi_b\in L^1(\Omega;\mathbb{R}^2)$ ([[AG-TD2-Density]]) there is $C>0$ such that for every $\psi\in W^{1,1}(\Omega)$ with $|TD^2\psi|(\Omega)<\infty$ and $\psi-\psi_b\in W^{1,1}_0(\Omega)$ and every integrable weak gradient $g$ of $\psi-P_0\psi$,
$$\int_\Omega\bigl(|\psi-P_0\psi|+|g|\bigr)\le C\bigl(1+|TD^2\psi|(\Omega)\bigr).$$

Here $|g|=\sqrt{g_1^2+g_2^2}$ and $|TD^2\cdot|(\Omega)$ is a real number, the finite value of the extended-real variation.

## Why it matters

It is the coercivity that makes minimizing sequences of [[AG-Class-B]] precompact after normalization: [[AG-Relaxed-Compactness]], and through it [[AG-Relaxed-Sublevels]] and [[AG-Relaxed-Existence]]. [[AG-Disk-Coercivity-Failure]] shows that on a disk the projection cannot be dropped.

## Proof idea

By contradiction, as in the paper. If the first estimate fails for every $C_0$, normalizing $u-P_0u$ gives $z_n\in W^{1,1}_0$ with $\|z_n\|_{W^{1,1}}=1$, $P_0z_n=0$ and $|TD^2z_n|(\Omega)\to0$. By [[AG-BD-Norm-Identity]] the fields $D^\perp z_n$ are bounded in $BD(\Omega)$, so the library's compact embedding of $BD(\Omega)$ into $L^1$ on a Lipschitz domain makes $Dz_n$ converge in $L^1$, and Poincaré's inequality for $W^{1,1}_0$ makes $z_n$ converge in $W^{1,1}$ to some $z\in W^{1,1}_0$ with $\|z\|_{W^{1,1}}=1$, $P_0z=0$ and $TD^2z=0$. Then $z\in\mathcal K_0$ and $P_0z=0$ give $z=0$ by [[AG-Kernel-Geometry]], a contradiction. The second estimate follows from the first applied to $\psi-\psi_b$ and the triangle inequality, with $P_0$ linear.

## Fidelity

Proposition 4.4, `prop:dense_coercivity`, line 944; estimates `eq:dense_zero_trace_coercivity` and `eq:dense_coercivity`.

- **Norm.** The $W^{1,1}$ norm is $\int|u|+\int|Du|$ with the Euclidean $|Du|$, for $Du$ any integrable weak gradient of $u-P_0u$ (CONVENTIONS, "Section 5"). Since $P_0u$ is a polynomial, a weak gradient of $u-P_0u$ exists whenever $u\in W^{1,1}$; the statement quantifies over any one.
- **Total variation.** "$TD^2u\in\mathcal M(\Omega;\mathbb{R}^2)$" is read as $|TD^2u|(\Omega)<\infty$, equivalent by the Riesz theorem ([[AG-Energy-Reading]]).
- **Domain.** The paper takes a bounded connected Lipschitz domain; the Lean assumes $\Omega$ open, bounded, connected with the Lipschitz boundary of the definition, as the paper does.
- **Projection.** The paper asserts that $P_0$ is a continuous linear projection onto $\mathcal K_0$; item 1 states it, as [[AG-Kernel-Projection-Properties]] does on its own. Continuity is the bound $\|P_0u\|_{W^{1,1}}\le C\|u\|_{L^1}$, which implies continuity on $W^{1,1}(\Omega)$.
- **One target.** Since 21 December 2026 the proposition is one target of the headline challenge, `dense_coercivity`, the conjunction of `kernelProj_isProjection` and `coercivity`.
- **Dependence.** The proof uses the library's compact embedding of $BD$ into $L^1$ on bounded Lipschitz domains of $\mathbb{R}^{n+1}$ (`bd_compact_embedding`), transported to the plane $\mathbb{R}\times\mathbb{R}$ of the statement, and Lemma 5.1 ([[AG-Relaxed-Closedness]]) for $TD^2z=0$. Poincaré's inequality for $W^{1,1}_0$ is proved in the package, from the fundamental theorem of calculus on horizontal lines.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.MainTheorems`

**Lean:** `CrowdCollision.dense_coercivity`, in `Papers.AshrafyanGomes2026.Headline`

```lean
CrowdCollision.dense_coercivity {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
  (hc : IsConnected Ω) (hL : CrowdCollision.HasLipschitzBoundary Ω) :
  ((∀ (u v : ℝ × ℝ → ℝ),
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
                            C * ∫ (p : ℝ × ℝ) in Ω, |u p|) ∧
    (∃ C₀,
        0 < C₀ ∧
          ∀ (u : ℝ × ℝ → ℝ),
            CrowdCollision.MemW110 Ω u →
              CrowdCollision.TD2Variation Ω u < ⊤ →
                ∀ (g₁ g₂ : ℝ × ℝ → ℝ),
                  MeasureTheory.IntegrableOn g₁ Ω MeasureTheory.volume →
                    MeasureTheory.IntegrableOn g₂ Ω MeasureTheory.volume →
                      CrowdCollision.HasWeakGrad Ω (fun p => u p - CrowdCollision.kernelProj Ω u p)
                          g₁ g₂ →
                        ∫ (p : ℝ × ℝ) in Ω,
                            |u p - CrowdCollision.kernelProj Ω u p| + √(g₁ p ^ 2 + g₂ p ^ 2) ≤
                          C₀ * (CrowdCollision.TD2Variation Ω u).toReal) ∧
      ∀ (ψb : ℝ × ℝ → ℝ),
        CrowdCollision.MemW11 Ω ψb →
          (∃ g₁ g₂, CrowdCollision.HasTD2Density Ω ψb g₁ g₂) →
            ∃ C,
              0 < C ∧
                ∀ (ψ : ℝ × ℝ → ℝ),
                  CrowdCollision.MemW11 Ω ψ →
                    CrowdCollision.TD2Variation Ω ψ < ⊤ →
                      (CrowdCollision.MemW110 Ω fun p => ψ p - ψb p) →
                        ∀ (g₁ g₂ : ℝ × ℝ → ℝ),
                          MeasureTheory.IntegrableOn g₁ Ω MeasureTheory.volume →
                            MeasureTheory.IntegrableOn g₂ Ω MeasureTheory.volume →
                              CrowdCollision.HasWeakGrad Ω
                                  (fun p => ψ p - CrowdCollision.kernelProj Ω ψ p) g₁ g₂ →
                                ∫ (p : ℝ × ℝ) in Ω,
                                    |ψ p - CrowdCollision.kernelProj Ω ψ p| +
                                      √(g₁ p ^ 2 + g₂ p ^ 2) ≤
                                  C * (1 + (CrowdCollision.TD2Variation Ω ψ).toReal)
```

**Proof record:** [[AG-Coercivity.proof]]

## Lean dependencies

- [[AG-Kernel-Projection]]
- [[AG-Lipschitz-Boundary]]
- [[AG-TD2-Density]]
- [[AG-TD2-Variation]]
- [[AG-W11]]
- [[AG-W110]]
- [[AG-Weak-Gradient]]
- [[AG-Zero-Trace-Kernel]]
<!-- generated:end -->
