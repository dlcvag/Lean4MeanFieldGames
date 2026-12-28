---
type: "definition"
title: "Standing assumptions on the data (Assumption hp)"
summary: "Bounded nondegenerate box, T > 0, continuous data, a strictly convex differentiable Hamiltonian with r-growth and an increasing coupling with (q-1)-growth."
tags: ["mean-field-games", "time-dependent", "neumann"]
aliases: []
lean: ["GomesRicciardiChallenge.Hypothesis", "GomesRicciardiChallenge.Hypothesis.mk"]
task: ""
sources: ["gomesTimeDependentFirstOrder2024"]
authored_by: ["claude"]
---
## Statement

Let $a,b\in\mathbb{R}^N$, $T\in\mathbb{R}$, a Hamiltonian $H(x,p)$ with a function $H_p(x,p)\in\mathbb{R}^N$, a coupling $f(t,x,m)$, an initial density $m_0(x)$, an inflow $j(t,x)$, a terminal cost $u_T(x)$, and numbers $q,r,C$. They satisfy the **standing assumptions** if:
- $N\ge1$, $T>0$, $a_i < b_i$ for every $i$, $q>1$, $r>1$ and $C>0$, so that $\Omega$ is the [[GR-Box-And-Cylinder|box]];
- $m_0$ is continuous and nonnegative on $\Omega$; $u_T$ is $C^1$ on $\overline{\Omega}$; $j$ is continuous and nonnegative on the lateral set $[0,T]\times\partial\Omega$;
- $H$ is continuous on $\Omega\times\mathbb{R}^N$; for each $x\in\Omega$, $H(x,\cdot)$ is strictly convex, and differentiable at every $p$ with gradient $H_p(x,p)$; and $C^{-1}|p|^r-C\le H(x,p)\le C(|p|^r+1)$ for $x\in\Omega$ and all $p$;
- $f$ is continuous on $[0,T]\times\Omega\times(0,\infty)$; for $t\in[0,T]$ and $x\in\Omega$, $f(t,x,\cdot)$ is strictly increasing on $(0,\infty)$, satisfies $C^{-1}m^{q-1}-C\le f(t,x,m)\le C(m^{q-1}+1)$ for $m>0$, and $f(t,x,m)\to f(t,x,0)$ as $m\to0^+$.

## Why it matters

These are the hypotheses of both halves of the main theorem ([[GR-Theorem-Mainalt-Existence]], [[GR-Theorem-Mainalt-Uniqueness]]), with the [[GR-Positive-Data|positive data]], the [[GR-Even-Hamiltonian|even Hamiltonian]], the [[GR-Holder-Hamiltonian|Hölder condition]] and the [[GR-Uniqueness-Exponent|uniqueness exponent]]. The package proves that all of them can hold at once (`Papers.GomesRicciardi2026.NonVacuity`).

## Fidelity

This is Assumption `hp` (`final_version.tex`, l. 603–621), with item `item10` of Assumption `hprect` (l. 2342).

- **Tacit conditions.** $N\ge1$ and $T>0$ are not printed among the assumptions; the paper takes them throughout. $a_i < b_i$ is item `item10`.
- **Closures.** The paper's $m_0\in C(\Omega)$, $u_T\in C^1(\overline{\Omega})$ and $j\in C([0,T]\times\partial\Omega)$ (item `item1`) are as printed. $u_T\in C^1(\overline{\Omega})$ is read as $C^1$ on the closed box in Mathlib's sense, which for a closed box with nonempty interior is the usual meaning (`docs/drafts/GomesRicciardi2026/DESIGN.md`, question 4).
- **The coupling at $m=0$.** The paper's $f$ is defined for $m>0$ only (item `item3`), but its value $f(t,x,0)$ is used (l. 653–655, 2046). The challenge takes $f$ defined for every $m$ and asks right-continuity at $0$, which determines $f(t,x,0)$; values for $m<0$ never enter. The owner decided this on 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 3).
- **Differentiability.** $H_p$ is given as a function and tied to $H$ by the derivative at each point; no continuity of $H_p$ is assumed, as in the paper.
- **The paper's example** (l. 770–774) does not satisfy these assumptions as printed: see rows 1 and 2 of `paper_registry/misprints/GomesRicciardi2026.md`. The package proves a corrected instance instead (question 21).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `GomesRicciardiChallenge.Hypothesis`, in `Papers.GomesRicciardi2026.Spec.Definitions`

```lean
GomesRicciardiChallenge.Hypothesis {N : ℕ} (a b : GomesRicciardiChallenge.Point N) (T : ℝ)
  (H : GomesRicciardiChallenge.Point N → GomesRicciardiChallenge.Point N → ℝ)
  (Hp :
    GomesRicciardiChallenge.Point N →
      GomesRicciardiChallenge.Point N → GomesRicciardiChallenge.Point N)
  (f : ℝ → GomesRicciardiChallenge.Point N → ℝ → ℝ) (m0 : GomesRicciardiChallenge.Point N → ℝ)
  (j : GomesRicciardiChallenge.SpaceTime N → ℝ) (uT : GomesRicciardiChallenge.Point N → ℝ)
  (q r C : ℝ) : Prop
```

## Lean dependencies

- [[GR-Box-And-Cylinder]]
<!-- generated:end -->
