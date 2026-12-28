---
type: "theorem"
title: "Limits of sequences with bounded energy (Lemma 5.1)"
summary: "A $W^{1,1}$ limit of $\\psi_n\\in\\mathcal B$ with bounded $\\mathcal J$ lies in $\\mathcal B$, the measures $TD^2\\psi_n$ converge weakly-*, and $\\mathcal J$ is lower semicontinuous."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.relaxed_closedness"]
challenge: "Challenges.Papers.AshrafyanGomes2026.Supplementary"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega\subseteq\mathbb{R}^2$ be open and $\psi_b$ a lifting. Let $\psi_n\in$ [[AG-Class-B|$\mathcal B$]] with $\psi_n\to\psi$ in $W^{1,1}(\Omega)$ ([[AG-W11-Convergence]]) and $\sup_n\mathcal J[\psi_n]<\infty$. Then $\psi\in\mathcal B$, $TD^2\psi_n\stackrel{*}{\rightharpoonup}TD^2\psi$ ([[AG-TD2-Weak-Star]]) for the whole sequence, and
$$\mathcal J[\psi]\le\liminf_{n\to\infty}\mathcal J[\psi_n].$$

## Why it matters

It is the closedness of the sublevels of $\mathcal J$ that makes the direct method work: [[AG-Relaxed-Compactness]], [[AG-Relaxed-Sublevels]], [[AG-Relaxed-Existence]] and the lower bound of [[AG-Relaxation-Identity]].

## Proof idea

The energy bound gives a weak-* convergent subsequence of $\mu_n$ in the dual of $C_0$; strong $W^{1,1}$ convergence gives convergence of the pairings with test fields, so the limit is $TD^2\psi$ and is independent of the subsequence, whence the whole sequence converges. Lower semicontinuity of the variation under weak-* convergence gives the bound, and the trace condition passes to the limit since $W^{1,1}_0$ is closed.

## Fidelity

Lemma 5.1, `lem:relaxed_dense_closedness`, lines 1177–1231.

- **Stronger.** The Lean statement is for any open $\Omega$, with no A2 or A3, since the proof uses only openness; $\psi_b$ is any function. The paper assumes A2–A3.
- **Weak-* convergence.** Tested against continuous compactly supported fields, through the representing measures of [[AG-TD2-Measure]] (CONVENTIONS, "Section 5").
- **Norm.** Convergence is in the norm $\int|u|+\int|Du|$ ([[AG-W11-Convergence]]).
- **Energy.** $\mathcal J$ takes values in $[0,\infty]$, the $\liminf$ is in $[0,\infty]$, and $\sup_n\mathcal J[\psi_n]<\infty$ is stated as a finite bound $M$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary`

**Lean:** `CrowdCollision.relaxed_closedness`, in `Papers.AshrafyanGomes2026.RelaxedClosedness`

```lean
CrowdCollision.relaxed_closedness {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ}
  {ψs : ℕ → ℝ × ℝ → ℝ} (hψs : ∀ (n : ℕ), ψs n ∈ CrowdCollision.classB Ω ψb)
  (hconv : CrowdCollision.TendstoW11 Ω ψs ψ)
  (hbd : ∃ M < ⊤, ∀ (n : ℕ), CrowdCollision.energyB Ω (ψs n) ≤ M) :
  ψ ∈ CrowdCollision.classB Ω ψb ∧
    CrowdCollision.TD2WeakStar Ω ψs ψ ∧
      CrowdCollision.energyB Ω ψ ≤
        Filter.liminf (fun n => CrowdCollision.energyB Ω (ψs n)) Filter.atTop
```

**Proof record:** [[AG-Relaxed-Closedness.proof]]

## Lean dependencies

- [[AG-Class-B]]
- [[AG-TD2-Weak-Star]]
- [[AG-W11-Convergence]]
<!-- generated:end -->
