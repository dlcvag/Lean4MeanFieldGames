---
type: "theorem"
title: "Norm closedness of the almost-everywhere nonnegative cone in Lp"
summary: "For p at least 1, the set of almost-everywhere nonnegative functions in Lp is closed in the Lp norm topology."
tags: ["analysis", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.isClosed_nonnegCone"]
challenge: "Challenges.AnalysisBase.Lp.NonnegCone"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a measure space and let $p \in [1, \infty]$. Then the set
$$
\{f \in L^p(\mu) : 0 \le f \text{ }\mu\text{-almost everywhere}\}
$$
is closed in the norm topology of the real normed space $L^p(\mu)$.

## Why it matters

Combined with [[Convex-NonnegCone]], it yields weak sequential closedness of the nonnegative cone in $L^p(\mu)$ ([[Ae-Nonneg-Of-Weakly-Tendsto]]).

## Proof idea

Identify $\{f \in L^p(\mu) : 0 \le f \text{ }\mu\text{-a.e.}\}$ with the order interval $\{f \in L^p(\mu) : 0 \le f\}$, which is closed in $L^p(\mu)$ because the lattice order on $L^p(\mu)$ has closed intervals for $1 \le p \le \infty$.

## Fidelity

This result is standard and new to this project with no single source. The hypothesis $1 \le p$ enters via `[Fact (1 ≤ p)]`, which equips `Lp ℝ p μ` with its standard norm topology (for $0 \le p < 1$, Mathlib instead puts an `EMetricSpace` topology on `Lp` without `[Fact (1 ≤ p)]`). No $\sigma$-finiteness assumption on $\mu$ is required.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.NonnegCone`

**Lean:** `AnalysisBase.Lp.isClosed_nonnegCone`, in `AnalysisBase.Lp.NonnegCone`

```lean
AnalysisBase.Lp.isClosed_nonnegCone.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {p : ENNReal} [Fact (1 ≤ p)] : IsClosed {f | 0 ≤ᵐ[μ] ↑↑f}
```

**Proof record:** [[IsClosed-NonnegCone.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
