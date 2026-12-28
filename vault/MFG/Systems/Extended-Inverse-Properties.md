---
type: "theorem"
title: "Properties of the extended inverse"
summary: "For a coupling continuous, strictly increasing and unbounded above on [0, ∞), the extended inverse is unique, monotone and continuous, and is characterized by the complementarity conditions."
tags: ["mfg", "coupling", "project-lemma"]
aliases: []
lean: ["MFG.Systems.existsUnique_isExtendedInverse", "MFG.Systems.g_extendedInverse", "MFG.Systems.monotone_extendedInverse", "MFG.Systems.continuous_extendedInverse", "MFG.Systems.complementarity_iff_eq_extendedInverse"]
challenge: "Challenges.MFG.Systems.ExtendedInverse"
task: "EXTENDED-INVERSE-MONOTONE"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $g : \mathbb{R} \to \mathbb{R}$ be continuous and strictly increasing on $[0,\infty)$, and unbounded above there: $\sup_{m \ge 0} g(m) = +\infty$. Then, with $g^{-1}$ the [[Extended-Inverse|extended inverse]]:

1. there is exactly one extended inverse of $g$, and it is the canonical one;
2. $g(g^{-1}(z)) = z$ for $z \ge g(0)$;
3. $g^{-1}$ is monotone and continuous on $\mathbb{R}$;
4. for all real $m, z$: $m \ge 0$, $-z + g(m) \ge 0$ and $m(-z + g(m)) = 0$ hold together if and only if $m = g^{-1}(z)$.

## Why it matters

Item 4 is the pointwise form of the complementarity conditions for a density constrained to be nonnegative, and items 2–3 make $z \mapsto g^{-1}(z)$ a continuous monotone Nemytskii map; see [[Extended-Inverse-Power-Bounds]] for the growth that places it in $L^p$.

## Proof idea

Since $g$ is unbounded above, for $z \ge g(0)$ there is $M \ge 0$ with $g(M) > z$, and the intermediate value theorem on $[0, M]$ gives $m \ge 0$ with $g(m) = z$; strict monotonicity makes it unique. Monotonicity of $g^{-1}$ follows from that of $g$. Continuity is checked separately below $g(0)$ (where $g^{-1} = 0$), at $g(0)$, and above it, by bracketing $g^{-1}(z_0)$ between $m_0 \pm \varepsilon/2$. Item 4 splits on whether $m = 0$ or $g(m) = z$.

## Fidelity

No growth rate is assumed: unboundedness above is what existence needs, so $g(m) = e^m$ is covered. Lean writes it as `¬BddAbove (g '' Set.Ici 0)`. The two-sided power growth of [[Extended-Inverse-Power-Bounds]] implies it (`MFG.Systems.not_bddAbove_of_rpow_growth`). Item 1 states unique existence; the canonical choice `extendedInverse g` is the witness, and items 2–4 are about it. The identity $g^{-1}(g(m)) = m$ for $m \ge 0$ is `MFG.Systems.extendedInverse_apply_g`, and $g(g^{-1}(z)) = \max(z, g(0))$ follows from item 2 and the zero clause. The sign convention $-z + g(m)$ in item 4 is the slack $g(m) - z$. No printed source states this result: it is a project lemma (section 7 of `plan.md`), and the panel's agreement is the evidence that it is the statement wanted. Its Lean proof was adapted from an unpublished formalization, which is not cited as a source for the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Systems.ExtendedInverse`

**Lean:** `MFG.Systems.existsUnique_isExtendedInverse`, in `MFG.Systems.ExtendedInverse`

```lean
MFG.Systems.existsUnique_isExtendedInverse {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ici 0))
  (hg_mono : StrictMonoOn g (Set.Ici 0)) (hg_unbdd : ¬BddAbove (g '' Set.Ici 0)) :
  ∃! gInv, MFG.Systems.IsExtendedInverse g gInv
```

**Proof record:** [[Extended-Inverse-Properties.proof]]

## Lean dependencies

- [[Extended-Inverse]]
<!-- generated:end -->
