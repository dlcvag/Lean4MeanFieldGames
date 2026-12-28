---
type: "definition"
title: "Hamiltonian even in each momentum coordinate (Assumption hprect)"
summary: "H(x, p) does not change when one coordinate of p changes sign."
tags: ["mean-field-games", "time-dependent", "neumann"]
aliases: []
lean: ["GomesRicciardiChallenge.HypothesisEven"]
task: ""
sources: ["gomesTimeDependentFirstOrder2024"]
authored_by: ["claude"]
---
## Statement

A Hamiltonian $H$ is **even in each momentum coordinate** on the [[GR-Box-And-Cylinder|box]] $\Omega$ if, for every $x\in\Omega$, every coordinate $i$ and every $p\in\mathbb{R}^N$, $H(x,p')=H(x,p)$, where $p'$ is $p$ with its $i$-th coordinate replaced by $-p_i$.

## Why it matters

It is a hypothesis of the main theorem ([[GR-Theorem-Mainalt-Existence]], [[GR-Theorem-Mainalt-Uniqueness]]). It makes the even reflection of a subsolution across a face of the box again a subsolution, on which the regularization lemma and the Hölder estimates up to the boundary rest.

## Fidelity

This is item `item11` of Assumption `hprect` (`final_version.tex`, l. 2344–2347), word for word. Item `item10`, that $\Omega$ is a box, is the setting of the challenge itself and the conditions $a_i < b_i$ of the [[GR-Standing-Assumptions|standing assumptions]].

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `GomesRicciardiChallenge.HypothesisEven`, in `Papers.GomesRicciardi2026.Spec.Definitions`

```lean
GomesRicciardiChallenge.HypothesisEven {N : ℕ} (a b : GomesRicciardiChallenge.Point N)
  (H : GomesRicciardiChallenge.Point N → GomesRicciardiChallenge.Point N → ℝ) : Prop
```

## Lean dependencies

- [[GR-Box-And-Cylinder]]
<!-- generated:end -->
