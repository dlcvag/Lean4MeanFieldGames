---
type: "theorem"
title: "The perspective as a partial Legendre transform at positive density"
summary: "If m > 0 and L(j/m) is the supremum over p of -(j/m)p - h(p), attained at some p0, then p ↦ -jp - m h(p) attains its maximum, with value m L(j/m), so that sup_p (-jp - m h(p)) = m L(j/m)."
tags: ["analysis", "convex-analysis", "perspective", "legendre-transform"]
aliases: []
lean: ["AnalysisBase.Convex.perspective_legendre_eq"]
challenge: "Challenges.AnalysisBase.Convex.Perspective"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $L, h : \mathbb{R} \to \mathbb{R}$, $j \in \mathbb{R}$ and $m > 0$. Suppose
$$L(j/m) = \sup_{p \in \mathbb{R}} \bigl(-(j/m)\,p - h(p)\bigr)$$
and that this supremum is attained: there is $p_0$ with $-(j/m)p - h(p) \le -(j/m)p_0 - h(p_0)$ for all $p$. Then

1. there is $p_0$ with $-j p_0 - m\,h(p_0) = m\,L(j/m)$ and $-j p - m\,h(p) \le m\,L(j/m)$ for all $p$; and
2. $\sup_{p \in \mathbb{R}} \bigl(-jp - m\,h(p)\bigr) = m\,L(j/m)$.

## Why it matters

It identifies the two definitions of the perspective in the paper: the partial Legendre transform `gen_pers_func`, $F(x, j, m) = \sup_p(-jp - mH(x, p))$, and the formula `non-sing pers func`, $F(x, j, m) = m\,L(x, j/m)$, for $m > 0$. The statements about $m\,L(j/m)$ ([[Perspective-Function-Convex]], [[Perspective-Function-Derivatives]]) then apply to $F$.

## Proof idea

$-jp - m\,h(p) = m\bigl(-(j/m)p - h(p)\bigr)$, and multiplying by $m > 0$ preserves maximizers. The attained maximum of the inner function is $L(j/m)$, since the supremum of a function bounded above by its value at $p_0$ is that value.

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), equations `gen_pers_func` and `non-sing pers func`, `main.tex` lines 323–330, with `Legendre trans`, line 263.
2. Differences from the paper:
   - $h$ plays the role of $H(x, \cdot)$ at a fixed $x$ and is arbitrary; the paper's Assumption 1 (continuity and superlinearity, lines 412–421) is replaced by the hypothesis that the supremum defining $L(j/m)$ is attained.
   - **Attainment is a genuine hypothesis.** In Lean `⨆ p : ℝ, f p` is $0$ when $f$ is unbounded above. The hypothesis is stated as the existence of a global maximizer, which makes both suprema honest; a weaker form (some $p_0$ whose value is $L(j/m)$) would admit counterexamples such as $h(p) = -p^3$, $j = 0$, $m = 1$.
   - The Lean is pointwise in $(j, m)$ with $m > 0$. The case $m = 0$ of `gen_pers_func` is not covered.
3. Vacuity check: $h(p) = p^2/2$, $j = 0$, $m = 1$: $\sup_p(-p^2/2) = 0$ is attained at $p_0 = 0$, so $L(0) = 0$ satisfies the hypotheses, and the conclusion holds with $p_0 = 0$. The conclusion is about attained suprema, so no junk value of `⨆` enters.
4. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Perspective`

**Lean:** `AnalysisBase.Convex.perspective_legendre_eq`, in `AnalysisBase.Convex.Perspective`

```lean
AnalysisBase.Convex.perspective_legendre_eq {L h : ℝ → ℝ} {j m : ℝ} (hm : 0 < m)
  (hL : L (j / m) = ⨆ p, -(j / m * p) - h p)
  (hatt : ∃ p₀, ∀ (p : ℝ), -(j / m * p) - h p ≤ -(j / m * p₀) - h p₀) :
  (∃ p₀, -(j * p₀) - m * h p₀ = m * L (j / m) ∧ ∀ (p : ℝ), -(j * p) - m * h p ≤ m * L (j / m)) ∧
    ⨆ p, -(j * p) - m * h p = m * L (j / m)
```

**Proof record:** [[Perspective-Legendre-Representation.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
