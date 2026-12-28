---
type: "definition"
title: "Assumption 5: highest-order momentum term free of time, space and density"
summary: "H(t,x,p,m) minus H(t',x',p,0) is bounded by a modulus in m times a power of the growth, of lower order than alpha."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Hamiltonian.HypothesisHighestOrderFree", "TimeDependentMFGChallenge.Hamiltonian.HypothesisHighestOrderFree.mk", "TimeDependentMFGChallenge.Hamiltonian.HypothesisHighestOrderFree.R"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $\mathrm{hpow}$ be a witness of [[GU-Power-Growth-Assumption|basic power growth]] with constants $C,\alpha,\beta$ and potential $V$. A **witness of Assumption 5 for $\mathrm{hpow}$** is a function $R:\mathbb{R}\to\mathbb{R}$ with
- $R$ non-decreasing on $[0,\infty)$, and $R(m)\ge1$ for all $m\ge0$;
- for almost every $z\in Q$ (the [[GU-Cylinder|cylinder]] over the [[GU-Unit-Cube|unit cube]]), then almost every $z'\in Q$, all $p\in\mathbb{R}^d$ and all $m\ge0$,
$$
\bigl|H(z,p,m)-H(z',p,0)\bigr| \le C\,R(m)\Bigl(\Vert p\Vert_\infty^{\alpha}+V(z)+V(z')\Bigr)^{1-1/C}.
$$

It is data (a structure) that includes $R$.

## Why it matters

It is the hypothesis, beyond monotonicity and power growth, of [[GU-Theorem-Weak-Is-Strong]], [[GU-Theorem-Maximal-U-Exists]] and (through Assumption 6) [[GU-Theorem-Strong-Exists]]: it controls errors when approximating BV test functions.

## Fidelity

This is Assumption 5 (`onH.highest-order-p.has-no-txm`), `main.tex`, l. 661–668. Differences:

- **$R$.** The paper has $R:\mathbb{R}_0^+\to\mathbb{R}_0^+$ non-decreasing, and normalizes $R\ge1$ by adding a constant (l. 667). The Lean takes $R:\mathbb{R}\to\mathbb{R}$, monotone on $[0,\infty)$, with $R\ge1$ there as a field; values at negative arguments are irrelevant. It is part of the assumption's data.
- **Exponent.** The exponent $1-1/C$ uses the same $C$ as Assumption 2. The base is $\ge2$ because $V\ge1$, so the real power is the genuine one; but nothing forces $C>1$ (the normalization gives only $C\ge T$ at best), and for $C\le1$ the exponent is $\le0$ and the bound changes character.
- **Iterated a.e.** as in [[GU-No-Time-Space-High-Order]]. Sup norm as in [[GU-Power-Growth-Assumption]].

**Point for the author.**
- The exponent $1-1/C$ (Assumptions 5, 6): is $C>1$ (or $C\ge1$) intended?
- Iterated or product-null a.e. quantifiers (l. 662): the owner, an author of the paper, ruled on 16 December 2026 that either reading is acceptable and that the Lean keeps the iterated form (see [[GU-No-Time-Space-High-Order]]).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.Hamiltonian.HypothesisHighestOrderFree`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.Hamiltonian.HypothesisHighestOrderFree {d : ℕ} (T : ℝ)
  (H : TimeDependentMFGChallenge.SpaceTime d → TimeDependentMFGChallenge.Point d → ℝ → ℝ)
  {DpH :
    TimeDependentMFGChallenge.SpaceTime d →
      TimeDependentMFGChallenge.Point d → ℝ → TimeDependentMFGChallenge.Point d}
  (hpow : TimeDependentMFGChallenge.Hamiltonian.HypothesisPowerGrowth T H DpH) : Type
```

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-Power-Growth-Assumption]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
