---
type: "definition"
title: "Assumption 6: high-order momentum and density terms independent of time and space"
summary: "A triple-difference bound in which the high-order terms in p and in m cancel."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Hamiltonian.HypothesisJointHighOrderFree", "TimeDependentMFGChallenge.Hamiltonian.HypothesisJointHighOrderFree.mk"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $\mathrm{hpow}$ be a witness of [[GU-Power-Growth-Assumption|basic power growth]] with constants $C,\alpha,\beta$ and potential $V$. The pair satisfies **Assumption 6 for $\mathrm{hpow}$** if, for almost every $z$, then almost every $\bar z$, then almost every $\tilde z$ in the [[GU-Cylinder|cylinder]] over the [[GU-Unit-Cube|unit cube]] $Q$, all $p\in\mathbb{R}^d$ and all $m\ge0$,
$$
\bigl|H(z,p,m)-H(\bar z,p,0)-H(\tilde z,0,m)\bigr| \le C\Bigl(\Vert p\Vert_\infty^{\alpha(\beta-1)/\beta}+m^{\beta-1}+V(z)+V(\bar z)+V(\tilde z)\Bigr)^{1-1/C}.
$$

## Why it matters

It gives uniqueness of the density in [[GU-Theorem-Maximal-U-Exists]] (II), and is the high-order hypothesis of [[GU-Theorem-Strong-Exists]]; the paper observes that, under Assumption 2, it implies Assumptions 3, 4 and 5.

## Fidelity

This is Assumption 6 (`onH.high-order-pm.has-no-tx`), `main.tex`, l. 714–723. Three nested "almost every" quantifiers, as in [[GU-No-Time-Space-High-Order]]; the base of the power is $\ge3$ since $V\ge1$, and the exponent $1-1/C$ is that of [[GU-Highest-Order-Free]], with the same caveat when $C\le1$. Sup norm as in [[GU-Power-Growth-Assumption]]. The Lean does not state that Assumption 6 implies 3, 4, 5; the theorem [[GU-Theorem-Strong-Exists]] does not use those implications as hypotheses.

**Point for the author.**
- Is $C>1$ intended, given the exponent $1-1/C$?
- Iterated or product-null a.e. quantifiers (l. 715): the owner, an author of the paper, ruled on 16 December 2026 that either reading is acceptable and that the Lean keeps the iterated form (see [[GU-No-Time-Space-High-Order]]).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.Hamiltonian.HypothesisJointHighOrderFree`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.Hamiltonian.HypothesisJointHighOrderFree {d : ℕ} (T : ℝ)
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
