---
type: "theorem"
title: "Duality and optimality (Proposition 5.7)"
summary: "The infimum of $J$ on $\\mathcal A$ is $\\pi^{-1}$ times the maximum of $\\int Z\\cdot TD^2\\psi_b$ over $\\mathcal Z$, and minimizers are characterized by a certificate $Z\\in\\mathcal Z$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.dense_duality_optimality"]
challenge: "Challenges.Papers.AshrafyanGomes2026.MainTheorems"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega\subseteq\mathbb{R}^2$ be open and $\psi_b\in$ [[AG-Class-A|$\mathcal A$]] with lifting $\psi_b$, with a [[AG-TD2-Density|density]] $(g_1,g_2)$ of $TD^2\psi_b$. Let $\mathcal Z$ be the set of [[AG-Dual-Field|dual fields]].

1. **Duality.** There is $Z\in\mathcal Z$ with $\int_\Omega W\cdot g\le\int_\Omega Z\cdot g$ for every $W\in\mathcal Z$ (the maximum is attained), and
$$\inf_{\psi\in\mathcal A}J[\psi]=\pi^{-1}\int_\Omega Z\cdot g,$$
as an equality in $[0,\infty]$ with the energy converted by $\mathrm{ofReal}$.
2. **Certificate.** For $\psi\in\mathcal A$ with density $(g_1,g_2)$ of $TD^2\psi$: $\psi$ minimizes $J$ on $\mathcal A$ if and only if there is $Z\in\mathcal Z$ with $Z\cdot TD^2\psi=|TD^2\psi|$ almost everywhere in $\Omega$, in the Euclidean norm.
3. **Maximizers.** If $Z\in\mathcal Z$ attains the maximum of item 1 and $\psi$ minimizes $J$ on $\mathcal A$, then $Z\cdot TD^2\psi=|TD^2\psi|$ almost everywhere in $\Omega$.

## Why it matters

With [[AG-Relaxed-Existence]] and [[AG-Relaxation-Identity]] the common value is also $\min_{\mathcal B}\mathcal J$. The certificate is the weak Euler–Lagrange condition used to verify minimality in the examples of Section 6.

## Proof idea

By Hahn–Banach, in the $L^1$ closure $M$ of $\{TD^2h:h\in\mathcal V_0\}$ ([[AG-Admissible-Variations]]), $\inf_{\mathcal A}\int|g+m|$ is the distance of $g=TD^2\psi_b$ to $M$, which is the maximum of $\int Z\cdot g$ over $Z\in L^\infty$ with $|Z|\le1$ annihilating $M$; this is the set $\mathcal Z$. The certificate and the maximizer statement follow from the equality case $\int Z\cdot TD^2\psi=\int|TD^2\psi|$.

## Fidelity

Proposition 5.7, `prop:dense_duality`, lines 1821–1924; equation `eq:weak_EL_certificate`.

- **Stronger.** All three targets are for any open $\Omega$, with no A2 or A3.
- **Min over $\mathcal B$.** The paper writes $\min_{\mathcal B}\mathcal J=\inf_{\mathcal A}J=\pi^{-1}\max_{\mathcal Z}\int Z\cdot TD^2\psi_b$. The Lean target 1 states the second equality and the attainment of the maximum; the first equality is Theorems 5.4 and 5.6 ([[AG-Relaxed-Existence]], [[AG-Relaxation-Identity]]). Item 1 is for the lifting $\psi_b\in\mathcal A$ itself, as in the paper where $g=TD^2\psi_b$.
- **Certificate.** The paper's condition in `eq:weak_EL_certificate` asks that $Z\in L^\infty$, $|Z|\le1$, $Z\cdot TD^2\psi=|TD^2\psi|$ and $\int Z\cdot TD^2h=0$ for $h\in\mathcal V_0$; the Lean requires $Z\in\mathcal Z$ and the pointwise equality, the same list. The density is any one of $TD^2\psi$.
- **Proposition 5.8** (the smooth optimality condition `prop:dense_smooth_optimality`) is stated separately, as [[AG-Smooth-Optimality]]: its natural boundary condition needs the outer normal and arclength on a Lipschitz boundary.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.MainTheorems`

**Lean:** `CrowdCollision.dense_duality_optimality`, in `Papers.AshrafyanGomes2026.Headline`

```lean
CrowdCollision.dense_duality_optimality {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb : ℝ × ℝ → ℝ}
  (hψb : ψb ∈ CrowdCollision.classA Ω ψb) {gb₁ gb₂ : ℝ × ℝ → ℝ}
  (hgb : CrowdCollision.HasTD2Density Ω ψb gb₁ gb₂) :
  (∃ Z₁ Z₂,
      CrowdCollision.IsDualField Ω Z₁ Z₂ ∧
        (∀ (W₁ W₂ : ℝ × ℝ → ℝ),
            CrowdCollision.IsDualField Ω W₁ W₂ →
              ∫ (p : ℝ × ℝ) in Ω, W₁ p * gb₁ p + W₂ p * gb₂ p ≤
                ∫ (p : ℝ × ℝ) in Ω, Z₁ p * gb₁ p + Z₂ p * gb₂ p) ∧
          ⨅ ψ ∈ CrowdCollision.classA Ω ψb, ENNReal.ofReal (CrowdCollision.energyA Ω ψ) =
            ENNReal.ofReal (Real.pi⁻¹ * ∫ (p : ℝ × ℝ) in Ω, Z₁ p * gb₁ p + Z₂ p * gb₂ p)) ∧
    (∀ ψ ∈ CrowdCollision.classA Ω ψb,
        ∀ (g₁ g₂ : ℝ × ℝ → ℝ),
          CrowdCollision.HasTD2Density Ω ψ g₁ g₂ →
            ((∀ χ ∈ CrowdCollision.classA Ω ψb,
                CrowdCollision.energyA Ω ψ ≤ CrowdCollision.energyA Ω χ) ↔
              ∃ Z₁ Z₂,
                CrowdCollision.IsDualField Ω Z₁ Z₂ ∧
                  ∀ᵐ (p : ℝ × ℝ) ∂MeasureTheory.volume.restrict Ω,
                    Z₁ p * g₁ p + Z₂ p * g₂ p = √(g₁ p ^ 2 + g₂ p ^ 2))) ∧
      ∀ (Z₁ Z₂ : ℝ × ℝ → ℝ),
        CrowdCollision.IsDualField Ω Z₁ Z₂ →
          (∀ (W₁ W₂ : ℝ × ℝ → ℝ),
              CrowdCollision.IsDualField Ω W₁ W₂ →
                ∫ (p : ℝ × ℝ) in Ω, W₁ p * gb₁ p + W₂ p * gb₂ p ≤
                  ∫ (p : ℝ × ℝ) in Ω, Z₁ p * gb₁ p + Z₂ p * gb₂ p) →
            ∀ ψ ∈ CrowdCollision.classA Ω ψb,
              (∀ χ ∈ CrowdCollision.classA Ω ψb,
                  CrowdCollision.energyA Ω ψ ≤ CrowdCollision.energyA Ω χ) →
                ∀ (g₁ g₂ : ℝ × ℝ → ℝ),
                  CrowdCollision.HasTD2Density Ω ψ g₁ g₂ →
                    ∀ᵐ (p : ℝ × ℝ) ∂MeasureTheory.volume.restrict Ω,
                      Z₁ p * g₁ p + Z₂ p * g₂ p = √(g₁ p ^ 2 + g₂ p ^ 2)
```

**Proof record:** [[AG-Dense-Duality.proof]]

## Lean dependencies

- [[AG-Class-A]]
- [[AG-Dual-Field]]
- [[AG-TD2-Density]]
<!-- generated:end -->
