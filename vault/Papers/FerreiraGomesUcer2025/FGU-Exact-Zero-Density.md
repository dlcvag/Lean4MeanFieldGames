---
type: "definition"
title: "The Hamiltonian and the flux at zero density, in the exact form"
summary: "Both are limits as the density tends to zero: the Hamiltonian in the extended reals, the flux in R^d."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGExact.extendedH", "StationaryMFGExact.flux", "StationaryMFGExact.FluxLimit", "StationaryMFGExact.FluxLimit.mk"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $H$ and $D_pH$ be functions as in [[FGU-Exact-Monotone-Hamiltonian]].

- The **extended Hamiltonian** at $(x,p,m)$ is $H(x,p,m)$ if $m > 0$. If $m \le 0$, it is the limit of $H(x,p,s)$ as $s \to 0^+$, in $\mathbb{R} \cup \{\infty\}$; where there's no limit, its value is unspecified.
- The **flux** $J$ at $(x,p,m)$ is $m \, D_pH(x,p,m)$ if $m > 0$. If $m \le 0$, it is the limit of $s \, D_pH(x,p,s)$ as $s \to 0^+$, in $\mathbb{R}^d$; where there's no limit, its value is unspecified.

The function $D_pH$ satisfies **(H3)** if, for almost every $x$ in the [[FGU-Exact-Torus|unit cube]], the limit of $s \, D_pH(x,p,s)$ as $s \to 0^+$ exists for every $p$, and $(p,m) \mapsto J(x,p,m)$ is continuous on $\mathbb{R}^d \times [0,\infty)$.

## Why it matters

A solution's density may vanish on a set of positive measure, and the equations need values there.

## Fidelity

These are (H2), `a:Hat0`, and (H3), `a:mDpHat0`.

- **The Hamiltonian.** The limit exists for almost every $x$ and every $p$ when $H$ is monotone. The paper observes this in `rmk:cxty`, and it is proved here as [[FGU-Exact-Extended-Hamiltonian-Limit]]. So the unspecified value never enters, and (H2) isn't a separate hypothesis.
- **The flux.** The paper determines $J$ from $D_pH$, and so does this definition. In [[FGU-Limiting-Flux]], $J$ is a separate function supplied with the assumption. Under congestion growth, (H3) is assumed and gives the limit. Under simple power growth, the bound on $D_pH$ forces the limit to be $0$.
- **Negative density.** Lean's functions are total. The values for $m < 0$ don't matter, since a solution's density is nonnegative almost everywhere.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGExact.extendedH`, in `Papers.FerreiraGomesUcer2025.Spec.Exact`

```lean
StationaryMFGExact.extendedH {d : ℕ}
  (H : StationaryMFGExact.Point d → StationaryMFGExact.Point d → ℝ → ℝ)
  (x p : StationaryMFGExact.Point d) (m : ℝ) : WithTop ℝ
```

## Lean dependencies

- [[FGU-Exact-Torus]]
<!-- generated:end -->
