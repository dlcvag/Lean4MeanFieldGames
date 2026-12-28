---
type: "definition"
title: "Hölder dependence of the Hamiltonian on x, and the growth exponents (items 6.5 and 7)"
summary: "|H(x, xi) - H(y, xi)| <= C (1 + |xi|)^theta |x - y|^varsigma with theta (N+1) < r varsigma, and r > N (q - 1)."
tags: ["mean-field-games", "time-dependent", "neumann"]
aliases: []
lean: ["GomesRicciardiChallenge.HypothesisHolder"]
task: ""
sources: ["gomesTimeDependentFirstOrder2024"]
authored_by: ["claude"]
---
## Statement

A Hamiltonian $H$ satisfies the **Hölder condition** on the [[GR-Box-And-Cylinder|box]] $\Omega$ with exponents $q,r$ if:
- there are $\theta>0$, $0 < \varsigma\le1$ with $\theta(N+1) < r\varsigma$, and $C_H$, such that $|H(x,\xi)-H(y,\xi)|\le C_H(1+|\xi|)^\theta|x-y|^\varsigma$ for all $x,y\in\Omega$ and $\xi\in\mathbb{R}^N$, with the Euclidean norm; and
- $N(q-1) < r$.

## Why it matters

It is a hypothesis of the main theorem ([[GR-Theorem-Mainalt-Existence]], [[GR-Theorem-Mainalt-Uniqueness]]). The first part controls the error of regularizing a subsolution by convolution; the second gives the partial Hölder estimate in time of `lem:holder`.

## Fidelity

These are items `item6.5` and `item7` of Assumption `hp2` (`final_version.tex`, l. 703–709), which `thm:mainalt` keeps (l. 2412); the other items of `hp2` concern smooth domains and are dropped there. The paper calls the constant $C$; the challenge names it $C_H$ and quantifies it existentially with $\theta$ and $\varsigma$, as the paper does. No sign is asked of $C_H$; it is nonnegative whenever $\Omega$ has two distinct points.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `GomesRicciardiChallenge.HypothesisHolder`, in `Papers.GomesRicciardi2026.Spec.Definitions`

```lean
GomesRicciardiChallenge.HypothesisHolder {N : ℕ} (a b : GomesRicciardiChallenge.Point N)
  (H : GomesRicciardiChallenge.Point N → GomesRicciardiChallenge.Point N → ℝ) (q r : ℝ) : Prop
```

## Lean dependencies

- [[GR-Box-And-Cylinder]]
<!-- generated:end -->
