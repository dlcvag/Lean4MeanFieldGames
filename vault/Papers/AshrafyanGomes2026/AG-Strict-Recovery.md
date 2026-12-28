---
type: "theorem"
title: "Boundary-preserving strict TD$^2$-recovery (Theorem 5.5)"
summary: "Every $\\psi\\in\\mathcal B$ is the strict limit of smooth elements of $\\mathcal A$ with the same trace: $W^{1,1}$ convergence, weak-* convergence of $TD^2$ and convergence of the variations."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.strict_recovery"]
challenge: "Challenges.Papers.AshrafyanGomes2026.MainTheorems"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega\subseteq\mathbb{R}^2$ be open, $\psi_b$ a lifting and $\psi\in$ [[AG-Class-B|$\mathcal B$]]. Then there are $\psi_k$ with, for every $k$, $\psi_k\in$ [[AG-Class-A|$\mathcal A$]], $\psi_k$ smooth on $\Omega$ and $\psi_k-\psi\in$ [[AG-W110|$W^{1,1}_0(\Omega)$]], and
- $\psi_k\to\psi$ in $W^{1,1}(\Omega)$ ([[AG-W11-Convergence]]);
- $TD^2\psi_k\stackrel{*}{\rightharpoonup}TD^2\psi$ ([[AG-TD2-Weak-Star]]);
- $|TD^2\psi_k|(\Omega)\to|TD^2\psi|(\Omega)$ in $[0,\infty]$ ([[AG-TD2-Variation]]);
- consequently $J[\psi_k]\to\mathcal J[\psi]$ in $[0,\infty]$, with the energy of $\mathcal A$ converted by $\mathrm{ofReal}$.

## Why it matters

It is the recovery sequence that gives the upper bound of [[AG-Relaxation-Identity]], hence $\inf_{\mathcal B}\mathcal J=\inf_{\mathcal A}J$ and the density of $\mathcal A$ in $\mathcal B$ for the strict topology.

## Proof idea

A locally finite partition of unity and a mollification on each piece, with the product rule for $TD^2$ and an error that is made small in total variation and tends to $0$ in $W^{1,1}$; the corrections are supported away from the boundary or compactly in $\Omega$, so the traces agree, and the variations converge by lower semicontinuity and a limsup estimate.

## Fidelity

Theorem 5.5, `thm:TD_strict_recovery`, lines 1398–1645.

- **Stronger.** The Lean statement is for any open $\Omega$, with no A2 or A3, as the paper itself remarks that the proof uses only that $\Omega$ is open (line 1647).
- **Weak-* convergence.** Tested against continuous compactly supported fields through representing measures ([[AG-TD2-Measure]]).
- **Smoothness.** $C^\infty(\Omega)$ is $C^\infty$ on the open set $\Omega$ (the Lean statement is on $\Omega$, not on the plane); the function is smooth only on $\Omega$.
- **Norm.** As in [[AG-W11-Convergence]].
- **Variation.** The convergence of $|TD^2\psi_k|(\Omega)$ is in $[0,\infty]$ and stated as such.
- **Consequence.** $J[\psi_k]\to\mathcal J[\psi]$ uses $J=\mathcal J$ on $\mathcal A$ ([[AG-Energy-Reading]]).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.MainTheorems`

**Lean:** `CrowdCollision.strict_recovery`, in `Papers.AshrafyanGomes2026.Recovery`

```lean
CrowdCollision.strict_recovery {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ}
  (hψ : ψ ∈ CrowdCollision.classB Ω ψb) :
  ∃ ψs,
    (∀ (k : ℕ),
        ψs k ∈ CrowdCollision.classA Ω ψb ∧
          ContDiffOn ℝ (↑⊤) (ψs k) Ω ∧ CrowdCollision.MemW110 Ω fun p => ψs k p - ψ p) ∧
      CrowdCollision.TendstoW11 Ω ψs ψ ∧
        CrowdCollision.TD2WeakStar Ω ψs ψ ∧
          Filter.Tendsto (fun k => CrowdCollision.TD2Variation Ω (ψs k)) Filter.atTop
              (nhds (CrowdCollision.TD2Variation Ω ψ)) ∧
            Filter.Tendsto (fun k => ENNReal.ofReal (CrowdCollision.energyA Ω (ψs k))) Filter.atTop
              (nhds (CrowdCollision.energyB Ω ψ))
```

**Proof record:** [[AG-Strict-Recovery.proof]]

## Lean dependencies

- [[AG-Class-A]]
- [[AG-Class-B]]
- [[AG-TD2-Variation]]
- [[AG-TD2-Weak-Star]]
- [[AG-W11-Convergence]]
- [[AG-W110]]
<!-- generated:end -->
