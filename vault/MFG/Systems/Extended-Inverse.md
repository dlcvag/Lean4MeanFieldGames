---
type: "definition"
title: "Extended inverse of a coupling"
summary: "For g on [0, ∞), the map g⁻¹ : ℝ → [0, ∞) that is 0 below g(0) and inverts g above it."
tags: ["mfg", "coupling", "project-lemma"]
aliases: ["extended inverse"]
lean: ["MFG.Systems.IsExtendedInverse", "MFG.Systems.extendedInverse"]
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $g : \mathbb{R} \to \mathbb{R}$; only its values on $[0,\infty)$ matter. A function $g^{-1} : \mathbb{R} \to \mathbb{R}$ is an *extended inverse* of $g$ if $g^{-1}(z) \ge 0$ for every $z$, $g(g^{-1}(z)) = z$ whenever $z \ge g(0)$, and $g^{-1}(z) = 0$ whenever $z < g(0)$.

The canonical choice sends $z$ to some $m \ge 0$ with $g(m) = z$ if such an $m$ exists (chosen by the axiom of choice), and to $0$ otherwise.

## Why it matters

In stationary MFGs with a density constraint $m \ge 0$ and a coupling $g(m)$, the Fokker–Planck complementarity conditions $m \ge 0$, $g(m) \ge z$, $m\,(g(m) - z) = 0$ determine $m$ as $g^{-1}(z)$: see [[Extended-Inverse-Properties]]. The density can then be eliminated, leaving an equation for the value function alone.

## Behaviour

When $g$ is strictly increasing on $[0,\infty)$, the choice is unique wherever it is made, so `extendedInverse g (g m) = m` for $m \ge 0$, and `extendedInverse g z = 0` for $z < g(0)$, since no $m \ge 0$ then has $g(m) = z$. Without monotonicity the choice is arbitrary among the preimages, and without surjectivity onto $[g(0),\infty)$ the value $0$ also appears above $g(0)$; [[Extended-Inverse-Properties]] assumes continuity, strict monotonicity and unboundedness above on $[0,\infty)$, under which neither happens. For $g(m) = m^\beta$ with $\beta > 0$, $g^{-1}(z) = (z_+)^{1/\beta}$.

## Fidelity

`IsExtendedInverse` also records $g^{-1} \ge 0$, which "a map into $[0,\infty)$" expresses in the usual statement. Lean takes $g$ on all of $\mathbb{R}$ and uses only $[0,\infty)$. No printed source defines it in this form: it is a project definition (section 7 of `plan.md`), the standard inverse of a strictly increasing coupling extended by $0$ below $g(0)$. Its Lean was adapted from an unpublished formalization, which is not cited as a source.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.Systems.IsExtendedInverse`, in `MFG.Spec.Systems.ExtendedInverse`

```lean
MFG.Systems.IsExtendedInverse (g gInv : ℝ → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
