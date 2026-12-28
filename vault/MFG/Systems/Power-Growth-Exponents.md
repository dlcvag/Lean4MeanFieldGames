---
type: "definition"
title: "Exponents of the power-growth theory"
summary: "The density exponent beta + 1, the gradient exponent alpha (beta + 1) / beta, and the dual density exponent (beta + 1) / beta."
tags: ["mfg", "power-growth", "exponents"]
aliases: []
lean: ["MFG.Systems.PowerGrowth.betaBar", "MFG.Systems.PowerGrowth.gammaBar", "MFG.Systems.PowerGrowth.betaBar'"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

For real numbers $\alpha$ and $\beta$, the density exponent is $\bar\beta = \beta + 1$, the gradient exponent is $\bar\gamma = \alpha(\beta + 1)/\beta$, and the dual density exponent is $\bar\beta' = (\beta + 1)/\beta$. The definitions make sense for all real $\alpha$, $\beta$; with the convention $a/0 = 0$, $\bar\gamma = \bar\beta' = 0$ when $\beta = 0$. The definitions assume nothing. Each theorem about them in the library's power-growth module states the hypotheses it needs, always among $\alpha > 1$ and $\beta > 0$: for example $\bar\beta > 1$ is proved for $\beta > 0$, the identity $\beta - \beta/\alpha = \frac{\alpha - 1}{\alpha}\,\beta$ for $\alpha > 1$, and the identity $\bar\gamma = \alpha\,\bar\beta'$ for all real $\alpha$, $\beta$. The power-growth hypothesis [[Power-Growth-Hypothesis]] includes both.

## Why it matters

A solution of the power-growth mean-field game is sought in $L^{\bar\beta} \times W^{1,\bar\gamma}$ of the torus ([[Power-Growth-Product-Space]]), and the potential is taken in $L^{\bar\beta'}$. These exponents make each term of the mean-field game operator a Hölder pairing.

## Behaviour

For $\alpha > 1$ and $\beta > 0$: `betaBar_gt_one`, `betaBar'_gt_one` and `gammaBar_gt_one` give $\bar\beta, \bar\beta', \bar\gamma > 1$; `betaBar_holderConjugate` shows that $\bar\beta$ and $\bar\beta'$ are Hölder conjugate; `gammaBar_eq` gives $\bar\gamma = \alpha\bar\beta'$, and `beta_mul_betaBar'` gives $\beta\bar\beta' = \bar\beta$. All are in `MFG.Systems.PowerGrowth`.

## Fidelity

- **Source:** Ferreira–Gomes–Ucer (2025), the definition of $\bar\beta = \beta + 1$ and $\bar\gamma = \alpha(\beta+1)/\beta$ after the growth assumptions (lines 488–493 of the revised source), where $\bar\beta'$ is the conjugate exponent of $\bar\beta$ and the paper notes $\bar\gamma = \alpha\bar\beta'$.
- Here $\bar\beta'$ is defined by the formula $(\beta+1)/\beta$, which is the conjugate exponent of $\beta + 1$ when $\beta > 0$. The definitions are in `MFG.Spec.Systems.PowerGrowth`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.Systems.PowerGrowth.betaBar`, in `MFG.Spec.Systems.PowerGrowth`

```lean
MFG.Systems.PowerGrowth.betaBar (β : ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
