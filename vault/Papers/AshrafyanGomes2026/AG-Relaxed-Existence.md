---
type: "theorem"
title: "Existence of a minimizer in $\\mathcal B$ (Theorem 5.4)"
summary: "$\\mathcal J$ attains its minimum on $\\mathcal B$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.relaxed_existence"]
challenge: "Challenges.Papers.AshrafyanGomes2026.MainTheorems"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $(\Omega,\psi_b)$ satisfy the [[AG-Dense-Assumptions|dense assumptions]]. Then there is $\psi\in$ [[AG-Class-B|$\mathcal B$]] with $\mathcal J[\psi]\le\mathcal J[\chi]$ for every $\chi\in\mathcal B$.

The class $\mathcal B$ is nonempty since $\psi_b\in\mathcal A\subseteq\mathcal B$, so the minimum is a finite value in $[0,\infty)$.

## Why it matters

It is the existence result of the relaxed problem, whose value is the infimum of the original problem by [[AG-Relaxation-Identity]], and whose minimizers are characterized in [[AG-Dense-Duality]].

## Proof idea

The direct method: take a minimizing sequence in $\mathcal B$, normalize it by $P_0$ ([[AG-Relaxed-Compactness]]), extract a $W^{1,1}$-convergent subsequence, and conclude by the lower semicontinuity and closedness of [[AG-Relaxed-Closedness]], using that $\mathcal J[\hat\psi_n]=\mathcal J[\psi_n]$.

## Fidelity

Theorem 5.4, `thm:relaxed_dense_existence`, lines 1356–1385.

- **Attainment only.** The equality of the infimum over $\mathcal B$ with that over $\mathcal A$, $\inf_{\mathcal B}\mathcal J=\inf_{\mathcal A}J$, is a separate statement, Theorem 5.6 ([[AG-Relaxation-Identity]]).
- **Reading.** Minimum means attained in $[0,\infty]$.
- **Dependence.** Depends on [[AG-Relaxed-Compactness]] and so on the library's BD compact embedding.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.MainTheorems`

**Lean:** `CrowdCollision.relaxed_existence`, in `Papers.AshrafyanGomes2026.RelaxedExistence`

```lean
CrowdCollision.relaxed_existence {Ω : Set (ℝ × ℝ)} {ψb : ℝ × ℝ → ℝ}
  (hA : CrowdCollision.DenseAssumptions Ω ψb) :
  ∃ ψ ∈ CrowdCollision.classB Ω ψb,
    ∀ χ ∈ CrowdCollision.classB Ω ψb, CrowdCollision.energyB Ω ψ ≤ CrowdCollision.energyB Ω χ
```

**Proof record:** [[AG-Relaxed-Existence.proof]]

## Lean dependencies

- [[AG-Class-B]]
- [[AG-Dense-Assumptions]]
<!-- generated:end -->
