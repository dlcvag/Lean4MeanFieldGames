---
type: "definition"
title: "Assumption 3: high-order momentum terms free of density"
summary: "The dependence of H on the density, at fixed momentum, is controlled by lower-order terms."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Hamiltonian.HypothesisNoDensityHighOrder", "TimeDependentMFGChallenge.Hamiltonian.HypothesisNoDensityHighOrder.mk"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $\mathrm{hpow}$ be a witness of [[GU-Power-Growth-Assumption|basic power growth]] for $H$ and $D_pH$, with constants $C,\alpha,\beta$ and potential $V$. The pair satisfies **Assumption 3 for $\mathrm{hpow}$** if, for almost every $z\in Q$ (the [[GU-Cylinder|cylinder]] over the [[GU-Unit-Cube|unit cube]]), all $p\in\mathbb{R}^d$ and all $m\ge0$,
$$
\bigl|H(z,p,m)-H(z,p,0)\bigr| \le C\Bigl(\Vert p\Vert_\infty^{\alpha(\beta-1)/\beta} + m^{\beta-1} + V(z)\Bigr).
$$

## Why it matters

It yields the integrability of $(-u_t+H(t,x,Du,0))^+$ in [[GU-HJ-Upper-Integrability]]; it is an extra hypothesis, used in [[GU-Theorem-Weak-Exists]] for that conclusion and in [[GU-Theorem-Maximal-U-Exists]] (I).

## Fidelity

This is Assumption 3 (`onH.high-order-p.has-no-m`), `main.tex`, l. 642–648. The structure takes the witness `hpow` as an argument, so it uses the very $C$, $V$, $\alpha$, $\beta$ of Assumption 2, as the paper says ("as in Assumption 2"). Differences: sup norm in place of the Euclidean norm, as in [[GU-Power-Growth-Assumption]], and the normalization of $C$ and $V$ is the one built into that structure. All bases are $\ge0$ and exponents positive, so no real-power convention applies.

**Point for the author.** The constant $C$ and potential $V$ are those of the normalized Assumption 2 ($V\ge1$, $\int V^{\beta'}\le C$); see the question under [[GU-Power-Growth-Assumption]].

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.Hamiltonian.HypothesisNoDensityHighOrder`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.Hamiltonian.HypothesisNoDensityHighOrder {d : ℕ} (T : ℝ)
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
