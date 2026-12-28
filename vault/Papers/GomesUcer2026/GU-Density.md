---
type: "definition"
title: "Density in L^beta"
summary: "A function in L^beta of the cylinder that is nonnegative almost everywhere."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.IsDensity", "TimeDependentMFGChallenge.IsDensity.mk"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

For $T,\beta\in\mathbb{R}$ and a [[GU-Cylinder|space-time field]] $m$, we say $m$ is a **density in $L^\beta$** if $m\in L^\beta(Q)$ ($Q$ the [[GU-Cylinder|cylinder]] over the [[GU-Unit-Cube|unit cube]], and $L^\beta$ at the exponent $\beta$ read as an extended real) and $m(z)\ge0$ for almost every $z\in Q$.

The paper uses this only for $\beta>1$. The Lean predicate takes any real $\beta$ and reads $L^\beta$ as $L^p$ with the extended real $p=\max(\beta,0)$, which is $0$ when $\beta\le0$. Then $L^0$ asks only that $m$ be almost everywhere strongly measurable, and for $\beta<1$ the space is not a Lebesgue space in the paper's sense. So outside $\beta>1$ the predicate is not the paper's condition. No statement uses it there: every statement that uses it takes $\beta$ from [[GU-Power-Growth-Assumption|basic power growth]], which assumes $\beta>1$.

## Why it matters

It is the class of densities over which [[GU-Theorem-Maximal-U-Exists]] quantifies.

## Fidelity

This is $m\in L^\beta(Q;\mathbb{R}_0^+)$ at `main.tex`, l. 381, 407, 416. The exponent is converted by `ENNReal.ofReal β`; it is used only with $\beta>1$ from [[GU-Power-Growth-Assumption]]. The function is a bare representative; two densities equal almost everywhere are distinct objects, and conclusions are almost-everywhere statements.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.IsDensity`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.IsDensity {d : ℕ} (T β : ℝ) (m : TimeDependentMFGChallenge.STField d) :
  Prop
```

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
