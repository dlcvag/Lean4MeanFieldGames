---
type: "definition"
title: "The class of MFG value functions for a density"
summary: "The set of functions u such that (m,u) is a regular MFG pair."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.ValueClassU"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Space-time fields are functions on the [[GU-Cylinder|cylinder]] over the [[GU-Unit-Cube|unit cube]]. For data $T,H,D_pH,m_0,u_T$, exponents $\alpha,\beta$ and a space-time field $m$, the class $\mathcal{U}(m)$ is
$$
\mathcal{U}(m)=\{u:\ (m,u)\ \text{is a [[GU-Regular-MFG-Pair|regular MFG pair]]}\}.
$$

The paper defines $\mathcal{U}(m)$ only for data as in [[GU-Problem-Setting]], with $\alpha,\beta>1$ and a nonnegative density $m\in L^\beta(Q)$. The Lean set is defined for any data, exponents and field $m$, and outside that setting it is not the paper's class, for the reasons given in [[GU-Regular-MFG-Pair]]. No statement uses it there: every statement that uses it assumes [[GU-Problem-Setting]], takes $\alpha$ and $\beta$ from [[GU-Power-Growth-Assumption|basic power growth]], and supplies $m$ as a [[GU-Density|density]].

## Why it matters

It is the class of MFG value functions in [[GU-Theorem-Maximal-U-Exists]], where the maximal element and the uniqueness of $m$ are stated.

## Fidelity

This is $\mathcal{U}(m)$ of Definition 1.7, `main.tex`, l. 383–389. The paper lists the bounds (1.2)–(1.5) and two "equivalent conditions": $(m,u)$ solves Problem 1 in the sense of Definition 1.1, or Problem 2 in the sense of Definition 1.3. The Lean uses the first (through [[GU-MFG-Solution]]). The two are equivalent only under the hypotheses of Theorem 1.6, not in general.

- **Functions, not classes.** Two elements equal almost everywhere are distinct.
- **$m$.** The class is empty unless $m\in L^\beta$, $m\ge0$, since the bound (1.1) and [[GU-MFG-Solution]] require it; the paper takes $m\in L^\beta(Q;\mathbb{R}_0^+)$ as given.
- **Not stated.** That $\mathcal{U}(m)\subset\mathcal{S}(m)$ (l. 401), which the paper calls clear.

**Point for the author.** The two "equivalent conditions" are equivalent only under Theorem 1.6's hypotheses (existing finding `GU-EQUIVALENT-CONDITIONS`). The Lean uses the MFG-solution one. Is that the intended definition?

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.ValueClassU`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.ValueClassU {d : ℕ} (T : ℝ)
  (H : TimeDependentMFGChallenge.SpaceTime d → TimeDependentMFGChallenge.Point d → ℝ → ℝ)
  (DpH :
    TimeDependentMFGChallenge.SpaceTime d →
      TimeDependentMFGChallenge.Point d → ℝ → TimeDependentMFGChallenge.Point d)
  (m₀ uT : TimeDependentMFGChallenge.Field d) (α β : ℝ) (m : TimeDependentMFGChallenge.STField d) :
  Set (TimeDependentMFGChallenge.STField d)
```

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
