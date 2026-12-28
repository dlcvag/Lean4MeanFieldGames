---
type: "definition"
title: "Value regularizer and regularized power-growth operator"
summary: "The isotropic gamma-bar regularizer of the value component, with no density term, and the regularized operator A + eps J."
tags: ["mfg", "power-growth", "variational-inequality", "monotone-operators"]
aliases: []
lean: ["MFG.Weak.PowerGrowth.valueRegularizer", "MFG.Weak.PowerGrowth.regularizedOperator"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $X = L^{\bar\beta}(\mathbb{T}^d) \times W^{1,\bar\gamma}(\mathbb{T}^d)$ be the [[Power-Growth-Product-Space]] of a simple power-growth structure, with the [[Torus-Measure]] and the [[Torus-Sobolev-Space]], with $\bar\gamma > 1$ ([[Power-Growth-Exponents]]). The value regularizer $J : X \to X^*$ is
$$
\langle J(m, u), (\eta, v) \rangle = \langle R(u), v \rangle = \int_{\mathbb{T}^d} |u|^{\bar\gamma - 2}\,u\,v\,dx + \int_{\mathbb{T}^d} |Du|^{\bar\gamma - 2}\,Du \cdot Dv\,dx,
$$
where $R$ is the [[Torus-Isotropic-Regularizer]] of $W^{1,\bar\gamma}(\mathbb{T}^d)$ and $|Du|$ is the Euclidean length of the weak gradient. The density components $m$ and $\eta$ do not enter.

For $(H, D_pH)$ with [[Power-Growth-Monotone-Hypothesis|regularity and monotonicity]] and a [[Power-Growth-Hypothesis|simple power-growth structure]], a potential $V$ in $L^{\bar\beta'}$ of the unit cube ([[Power-Growth-Coordinate-Setting]]), and the [[Power-Growth-MFG-Operator]] $A$, and a real number $\varepsilon$, the regularized operator is $A + \varepsilon J$, that is $w \mapsto A(w) + \varepsilon J(w)$.

## Why it matters

For $\varepsilon > 0$ the regularized operator is coercive on the cone of nonnegative densities, so the variational inequality has a solution for each $\varepsilon$; the uniform estimate [[Uniform-Estimates-Split-Constant]] bounds these solutions independently of $\varepsilon$.

## Behaviour

`MFG.Weak.PowerGrowth.valueRegularizer_apply` gives $\langle J(w), z \rangle = \langle R(u), v \rangle$; `valueRegularizer_apply_density` gives $\langle J(w), (\eta, 0) \rangle = 0$ and `valueRegularizer_self_nonneg` gives $\langle J(w), w \rangle \ge 0$. `isMonotoneOperator_regularized` and `isHemicontinuousOperator_regularized` hold for $\varepsilon \ge 0$, and `isCoerciveOperator_regularized` for $\varepsilon > 0$. All are in `MFG.Weak.PowerGrowthRegularized`.

## Fidelity

- **Source:** Ferreira–Gomes–Ucer (2025), the last term of equation `defAepsi` (lines 924–930 of the revised source), $\varepsilon \int (|Du|^{\bar\gamma - 2} Du \cdot D\nu + |u|^{\bar\gamma - 2} u\,\nu)\,dx$, and the operator $A_\varepsilon$.
- It matches the source. The paper calls the term the Gâteaux derivative of $u \mapsto \frac{1}{\bar\gamma}\|u\|_{W^{1,\bar\gamma}}^{\bar\gamma}$, which holds for the norm $(\|u\|_{L^{\bar\gamma}}^{\bar\gamma} + \||Du|\|_{L^{\bar\gamma}}^{\bar\gamma})^{1/\bar\gamma}$; the formula, not that description, is what is defined here.
- The regularized operator is defined for every real $\varepsilon$; theorems assume $\varepsilon \ge 0$ or $\varepsilon > 0$. The definitions are in `MFG.Spec.Weak.PowerGrowthOperator`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.Weak.PowerGrowth.valueRegularizer`, in `MFG.Spec.Weak.PowerGrowthOperator`

```lean
MFG.Weak.PowerGrowth.valueRegularizer {d : ℕ}
  {H : MFG.Systems.PowerGrowth.Point d → MFG.Systems.PowerGrowth.Point d → ℝ → ℝ}
  {DpH :
    MFG.Systems.PowerGrowth.Point d →
      MFG.Systems.PowerGrowth.Point d → ℝ → MFG.Systems.PowerGrowth.Point d}
  (hpow : MFG.Systems.PowerGrowth.HypothesisPowerGrowth H DpH) (w : MFG.Weak.PowerGrowth.X hpow) :
  StrongDual ℝ (MFG.Weak.PowerGrowth.X hpow)
```

## Lean dependencies

- [[Power-Growth-Coordinate-Setting]]
- [[Power-Growth-Exponents]]
- [[Power-Growth-Hypothesis]]
- [[Power-Growth-Monotone-Hypothesis]]
- [[Power-Growth-Product-Space]]
- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
