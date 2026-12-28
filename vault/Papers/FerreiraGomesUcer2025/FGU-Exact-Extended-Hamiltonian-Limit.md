---
type: "theorem"
title: "The Hamiltonian has a limit at zero density"
summary: "A monotone Hamiltonian has a limit in the extended reals as the density tends to zero."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGExact.tendsto_extendedH"]
challenge: "Challenges.Papers.FerreiraGomesUcer2025.Exact"
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $H$ and $D_pH$ form a [[FGU-Exact-Monotone-Hamiltonian|monotone Hamiltonian]]. Then for almost every $x$ in the [[FGU-Exact-Torus|unit cube]] and every $p \in \mathbb{R}^d$, the limit of $H(x,p,m)$ as $m \to 0^+$ exists in $\mathbb{R}\cup\{\infty\}$, and it is the value at $(x,p,0)$ of the [[FGU-Exact-Zero-Density|extended Hamiltonian]].

## Why it matters

It is (H2), which the paper doesn't assume in its main theorems because it follows from monotonicity. It shows that the values at zero density in [[FGU-Exact-Solutions]] are the limits meant.

## Proof idea

Taking $p_1=p_2$ in the monotonicity inequality shows that $m \mapsto H(x,p,m)$ is nonincreasing. A nonincreasing function on $(0,\infty)$ tends to its supremum at $0^+$, which is finite or $+\infty$.

## Fidelity

This is the identity $H(x,p,0)=\lim_{m\to0^+}H(x,p,m)$ of `rmk:cxty`. The remark's other claims, the formula with the supremum and the convexity and lower semicontinuity in $p$, aren't stated here.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.FerreiraGomesUcer2025.Exact`

**Lean:** `StationaryMFGExact.tendsto_extendedH`, in `Papers.FerreiraGomesUcer2025.Exact.ZeroDensity`

```lean
StationaryMFGExact.tendsto_extendedH {d : ℕ}
  (H : StationaryMFGExact.Point d → StationaryMFGExact.Point d → ℝ → ℝ)
  (DpH : StationaryMFGExact.Point d → StationaryMFGExact.Point d → ℝ → StationaryMFGExact.Point d)
  (hmon : StationaryMFGExact.HypothesisMonotone H DpH) :
  ∀ᵐ (x : StationaryMFGExact.Point d) ∂StationaryMFGExact.cubeMeasure d,
    ∀ (p : StationaryMFGExact.Point d),
      Filter.Tendsto (fun m => ↑(H x p m)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (StationaryMFGExact.extendedH H x p 0))
```

**Proof record:** [[FGU-Exact-Extended-Hamiltonian-Limit.proof]]

## Lean dependencies

- [[FGU-Exact-Monotone-Hamiltonian]]
- [[FGU-Exact-Torus]]
- [[FGU-Exact-Zero-Density]]
<!-- generated:end -->
