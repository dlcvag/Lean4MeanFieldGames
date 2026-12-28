---
type: "theorem"
title: "Power bounds for the extended inverse"
summary: "If C⁻¹ m^β − C ≤ g(m) ≤ C m^β + C, then g⁻¹(z) is comparable to (z − g(0))_+^{1/β} up to constants."
tags: ["mfg", "coupling", "project-lemma"]
aliases: []
lean: ["MFG.Systems.extendedInverse_rpow_bounds"]
challenge: "Challenges.MFG.Systems.ExtendedInverse"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $\beta > 0$, and let $g : \mathbb{R} \to \mathbb{R}$ be continuous and strictly increasing on $[0,\infty)$ with two-sided power growth: $C_0^{-1} m^\beta - C_0 \le g(m) \le C_0 m^\beta + C_0$ for $m \ge 0$, with $C_0 > 1$. Then there is $C > 1$ such that for every real $z$
$$
\frac{(z - g(0))_+^{1/\beta}}{C} - C \;\le\; g^{-1}(z) \;\le\; C\,(z - g(0))_+^{1/\beta} + C,
$$
where $g^{-1}$ is the [[Extended-Inverse|extended inverse]] and $t_+ = \max(t, 0)$.

## Why it matters

These bounds turn growth of $z$ into growth of the density $g^{-1}(z)$, which is what places $g^{-1}$ of a Hamiltonian in an $L^p$ space.

## Proof idea

For $z \le g(0)$ both sides are trivial since $g^{-1}(z) = 0$. For $z > g(0)$ put $m = g^{-1}(z)$, so $g(m) = z$; the two growth bounds give $m^\beta$ between affine functions of $z - g(0)$, and the elementary inequality $(a + b)^{1/\beta} \le 2^{1/\beta}(a^{1/\beta} + b^{1/\beta})$ inverts them.

## Fidelity

The constant $C$ depends on $\beta$, $C_0$ and $g(0)$. The single constant $C_0 > 1$ and the shift by $g(0)$ are an equivalent normalization of separate constants and of $z_+$: enlarging the constants passes between them. No printed source states this result: it is a project lemma (section 7 of `plan.md`), and the panel's agreement is the evidence that it is the statement wanted. Its Lean proof was adapted from an unpublished formalization, which is not cited as a source for the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Systems.ExtendedInverse`

**Lean:** `MFG.Systems.extendedInverse_rpow_bounds`, in `MFG.Systems.ExtendedInverse`

```lean
MFG.Systems.extendedInverse_rpow_bounds {g : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
  (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_mono : StrictMonoOn g (Set.Ici 0))
  (hg_growth : ∃ C, 1 < C ∧ ∀ (m : ℝ), 0 ≤ m → C⁻¹ * m ^ β - C ≤ g m ∧ g m ≤ C * m ^ β + C) :
  ∃ C,
    1 < C ∧
      ∀ (z : ℝ),
        max (z - g 0) 0 ^ (1 / β) / C - C ≤ MFG.Systems.extendedInverse g z ∧
          MFG.Systems.extendedInverse g z ≤ C * max (z - g 0) 0 ^ (1 / β) + C
```

**Proof record:** [[Extended-Inverse-Power-Bounds.proof]]

## Lean dependencies

- [[Extended-Inverse]]
<!-- generated:end -->
