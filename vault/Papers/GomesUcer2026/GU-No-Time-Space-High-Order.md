---
type: "definition"
title: "Assumption 4: high-order momentum terms free of time and space"
summary: "Between two space-time points, H at zero density differs by lower-order terms only."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Hamiltonian.HypothesisNoTimeSpaceHighOrder", "TimeDependentMFGChallenge.Hamiltonian.HypothesisNoTimeSpaceHighOrder.mk"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $\mathrm{hpow}$ be a witness of [[GU-Power-Growth-Assumption|basic power growth]] with constants $C,\alpha,\beta$ and potential $V$. The pair satisfies **Assumption 4 for $\mathrm{hpow}$** if for almost every $z\in Q$ (the [[GU-Cylinder|cylinder]] over the [[GU-Unit-Cube|unit cube]]), and then for almost every $z'\in Q$, and all $p\in\mathbb{R}^d$,
$$
\bigl|H(z,p,0)-H(z',p,0)\bigr| \le C\Bigl(\Vert p\Vert_\infty^{\alpha(\beta-1)/\beta}+V(z)+V(z')\Bigr).
$$
The two quantifiers are nested: for a.e. $z$, the set of bad $z'$ is null.

## Why it matters

Together with [[GU-No-Density-High-Order]] it gives the integrability bound on $(-u_t+H(t,x,Du,0))^+$ for shifted value functions, used in [[GU-Theorem-Maximal-U-Exists]] (I).

## Fidelity

This is Assumption 4 (`onH.remedy-bound`), `main.tex`, l. 650–657. The Lean states "for a.e. $(t,x)$, for a.e. $(t',x')$" as an iterated almost-everywhere quantifier, as the paper's words read. By Fubini–Tonelli (for a measurable set of pairs) this is the same as almost every point of $Q\times Q$ for jointly measurable bounds, but the Lean does not assert measurability of the set, so the two may differ. Sup norm and normalization as in [[GU-Power-Growth-Assumption]].

**Owner's ruling.** Assumptions 4–6 have two or three "a.e." points. The owner, an author of the paper, ruled on 16 December 2026 that either reading is acceptable and that the Lean keeps the iterated form ("for a.e. $(t,x)$, a.e. $(t',x')$"). The bounds are measurable in $(t,x)$ and continuous in $(p,m)$, so the exceptional set should be measurable and the two readings agree by Fubini; this was argued by hand and is not proved in Lean. The separate findings `GU-REMEDY-BOUND-QUANTIFIERS` and `GU-TRIPLE-DEVIATION-QUANTIFIERS` stay open.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.Hamiltonian.HypothesisNoTimeSpaceHighOrder`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.Hamiltonian.HypothesisNoTimeSpaceHighOrder {d : ℕ} (T : ℝ)
  (H : TimeDependentMFGChallenge.SpaceTime d → TimeDependentMFGChallenge.Point d → ℝ → ℝ)
  {DpH :
    TimeDependentMFGChallenge.SpaceTime d →
      TimeDependentMFGChallenge.Point d → ℝ → TimeDependentMFGChallenge.Point d}
  (hpow : TimeDependentMFGChallenge.Hamiltonian.HypothesisPowerGrowth T H DpH) : Prop
```

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-Power-Growth-Assumption]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
