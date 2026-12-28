---
type: "definition"
title: "The Hamiltonian extended to zero mass"
summary: "The value of H for positive mass, and its right limit at zero otherwise, in the reals with infinity."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Hamiltonian.Hext"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

For $H$ as in [[FGU-Regularity-H]], on the [[FGU-Unit-Cube|coordinate space]], let $\widetilde H(x,p,m) \in \mathbb{R} \cup \{\infty\}$ be $H(x,p,m)$ if $m > 0$. If $m \le 0$, let it be the limit of $H(x,p,m')$ as $m' \to 0^+$, in the order topology on $\mathbb{R} \cup \{\infty\}$, when that limit exists, and an unspecified value, the same for every $m \le 0$, when it doesn't.

## Why it matters

It gives meaning to the Hamilton–Jacobi equation on the set where the density vanishes.

## Fidelity

This is the extension in (H2), `a:Hat0`. The paper defines it only at $m = 0$ and assumes that the limit exists. Differences:

- **Junk value.** `Classical.epsilon` gives an arbitrary value where no limit exists. Under [[FGU-Monotonicity-Assumption]] the limit exists for almost every $x$ and all $p$, because $H$ is then nonincreasing in $m$ (`rmk:cxty`). That's the paper's argument, and it isn't proved in Lean here. So (H2) isn't a hypothesis, as in the paper's main theorems, and proving that the limit exists is part of proving them.
- **Negative mass.** The value at $m < 0$ is the same limit. It doesn't matter where the theorems use it, because their solutions have $m \ge 0$ almost everywhere, by [[FGU-Solution-Regularity]].
- **Form.** The previous version here used Mathlib's `limUnder`. This one writes `Classical.epsilon` over the limits directly. Mathlib defines `limUnder` by the same choice, so the value is the same. This is argued here, not proved in Lean.

$H(x,p,0)$ may be $+\infty$, and it is never assumed to equal the supplied real value of $H$ at $m = 0$.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGChallenge.Hamiltonian.Hext`, in `Papers.FerreiraGomesUcer2025.Spec.Definitions`

```lean
StationaryMFGChallenge.Hamiltonian.Hext {d : ℕ}
  (H : StationaryMFGChallenge.Point d → StationaryMFGChallenge.Point d → ℝ → ℝ) :
  StationaryMFGChallenge.Point d → StationaryMFGChallenge.Point d → ℝ → WithTop ℝ
```

## Lean dependencies

- [[FGU-Unit-Cube]]
<!-- generated:end -->
