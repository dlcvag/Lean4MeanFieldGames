---
type: "definition"
title: "Legendre transform of the Hamiltonian"
summary: "The Lagrangian H*(x, p*), the supremum over p of p . p* - H(x, p)."
tags: ["mean-field-games", "time-dependent", "neumann"]
aliases: []
lean: ["GomesRicciardiChallenge.Hstar"]
task: ""
sources: ["gomesTimeDependentFirstOrder2024"]
authored_by: ["claude"]
---
## Statement

For a function $H$ of $(x,p)\in\mathbb{R}^N\times\mathbb{R}^N$, with $\mathbb{R}^N$ the [[GR-Box-And-Cylinder|coordinate space]] and $p\cdot p^*$ its dot product, its **Legendre transform** in the second variable is
$$H^*(x,p^*)=\sup_{p\in\mathbb{R}^N}\big(p\cdot p^*-H(x,p)\big),$$
taken as a real supremum: where the set of values is not bounded above, the supremum is $0$ by convention.

## Why it matters

The energy equality of a [[GR-Weak-Solution|weak solution]] contains $m\,H^*(x,H_p(x,\nabla u))$, which is the paper's $m\,L(x,w/m)$ for $w=-mH_p(x,\nabla u)$.

## Fidelity

The paper defines $H^*$ at l. 458. Under the growth condition of the [[GR-Standing-Assumptions|standing assumptions]], $H(x,p)\ge C^{-1}|p|^r-C$ with $r>1$ for $x\in\Omega$, so the supremum is finite and the convention for an unbounded supremum never applies at points of $\Omega$. The challenge evaluates $H^*$ only at points of the cylinder.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `GomesRicciardiChallenge.Hstar`, in `Papers.GomesRicciardi2026.Spec.Definitions`

```lean
GomesRicciardiChallenge.Hstar {N : ℕ}
  (H : GomesRicciardiChallenge.Point N → GomesRicciardiChallenge.Point N → ℝ)
  (x p : GomesRicciardiChallenge.Point N) : ℝ
```

## Lean dependencies

- [[GR-Box-And-Cylinder]]
<!-- generated:end -->
