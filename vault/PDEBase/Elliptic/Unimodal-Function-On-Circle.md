---
type: "definition"
title: "Unimodal function on a set homeomorphic to a circle"
summary: "A nonconstant real function on a topological circle that, along some parametrization, increases up to an angle and decreases afterwards."
tags: ["pde", "elliptic", "harmonic-functions", "project-lemma"]
aliases: []
lean: ["PDEBase.Elliptic.IsUnimodalOn"]
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $X$ be a topological space, $S \subseteq X$ and $g : X \to \mathbb{R}$. The function $g$ is *unimodal on $S$* if

- $g$ is nonconstant on $S$: there are $p, q \in S$ with $g(p) \ne g(q)$; and
- there are a homeomorphism $\gamma : \mathbb{S}^1 \to S$ (from the unit circle of $\mathbb{C}$) and an angle $\theta_0 \in (0, 2\pi)$ such that $t \mapsto g(\gamma(e^{it}))$ is monotone (non-decreasing) on $[0, \theta_0]$ and antitone (non-increasing) on $[\theta_0, 2\pi]$.

## Why it matters

Unimodality is the hypothesis on the boundary data in [[Harmonic-Unimodal-No-Critical-Points]]. It is invariant under homeomorphisms of the set (`IsUnimodalOn.comp_homeomorph`), the strict super- and sublevel sets $\{g > c\} \cap S$ and $\{g < c\} \cap S$ are preconnected, and the coordinate $x \mapsto x_1$ is unimodal on the unit circle of $\mathbb{R}^2$.

## Fidelity

No printed source states this definition in this form; it is a project definition of the shape of boundary data in the Kneser–Radó–Choquet type results. The parametrization may reverse orientation or start anywhere, since $\gamma$ is arbitrary. A constant function is excluded by the first clause. Monotone and antitone are weak, so plateaus are allowed.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Elliptic.IsUnimodalOn`, in `PDEBase.Spec.Elliptic.Unimodal`

```lean
PDEBase.Elliptic.IsUnimodalOn.{u_1} {X : Type u_1} [TopologicalSpace X] (g : X → ℝ) (S : Set X) :
  Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
