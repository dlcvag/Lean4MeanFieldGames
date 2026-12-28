---
type: "theorem"
title: "Upper bound on the ergodic constant of a stationary mean-field game"
summary: "At a minimum of a smooth periodic solution to the stationary Hamilton–Jacobi equation, the ergodic constant is bounded above by the supremum of the potential."
tags: ["mfg", "stationary-existence", "a-priori-estimates", "ergodic-constant"]
aliases: []
lean: ["MFG.StationaryExistence.ergodicConstant_le_sSup"]
challenge: "Challenges.MFG.StationaryExistence.FirstOrderEnergy"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \ge 0$ be an integer, let $\epsilon \ge 0$ and $\overline{H} \in \mathbb{R}$, let $V, u, m$ be [[Smooth-Periodic-Function|smooth $\mathbb{Z}^d$-periodic functions]] on $\mathbb{R}^d$ with $m(x) > 0$ for all $x \in \mathbb{R}^d$, and let $F : \mathbb{R} \to \mathbb{R}$ satisfy $F(s) \ge 0$ for all $s > 0$. Write $\partial_i$ for the [[Smooth-Periodic-Function|coordinate partial derivative]]. If $(u, m, \overline{H})$ satisfies the stationary Hamilton–Jacobi equation
$$
-\epsilon \sum_{i=1}^d \partial_i (\partial_i u)(x) + \frac{1}{2} \sum_{i=1}^d \bigl(\partial_i u(x)\bigr)^2 + V(x) = F\bigl(m(x)\bigr) + \overline{H}
$$
for all $x \in \mathbb{R}^d$, then
$$
\overline{H} \le \sup_{x \in \mathbb{R}^d} V(x).
$$

## Why it matters

This is the one-sided maximum-principle bound on the ergodic constant $\overline{H}$ in stationary mean-field games. Combined with the first-order energy estimate [[Stationary-MFG-First-Order-Energy-Bound]], it yields the two-sided bound [[Stationary-MFG-Ergodic-Constant-Bound]] on $\lvert \overline{H} \rvert$.

## Proof idea

Because $u$ is continuous and $\mathbb{Z}^d$-periodic, it attains a global minimum on the compact unit cube $[0, 1]^d$, hence on all of $\mathbb{R}^d$, at some point $x_0$. At $x_0$, every first partial derivative $\partial_i u(x_0)$ vanishes and every second partial derivative $\partial_i (\partial_i u)(x_0)$ is nonnegative. Since $\epsilon \ge 0$ and $F(m(x_0)) \ge 0$, evaluating the Hamilton–Jacobi equation at $x_0$ gives $\overline{H} \le V(x_0) \le \sup_{x \in \mathbb{R}^d} V(x)$.

## Fidelity

This is the local-coupling case of Gomes, Pimentel, and Voskanyan (`GPV`, 2016), Section 6.1, Proposition 6.1, printed p. 62.

**Restricted case.** The source's standing assumptions (p. 61) allow the coupling to be local, $F(m(x))$ with a scalar function $F$, or nonlocal, an operator $F : \mathcal{P}(\mathbb{T}^d) \to C^\infty(\mathbb{T}^d)$. This note proves only the local case with $F : \mathbb{R} \to \mathbb{R}$, so it proves less than the source: the nonlocal coupling is not covered. The scalar $F$ is the setting the formalization works in, as it keeps the statement elementary; the nonlocal case would need a separate statement. This note therefore does not count as the source's result.

Differences from the source:
- Functions on the torus $\mathbb{T}^d$ are represented as smooth $\mathbb{Z}^d$-periodic lifts (`SmoothPeriodic d`) on `EuclideanSpace ℝ (Fin d)`, and $F$ is totalized as `F : ℝ → ℝ` with nonnegativity required only on $(0, \infty)$.
- The Fokker–Planck equation and the unit-mass normalization $\int m = 1$ from `(6.1)` are omitted, as they are not used in the minimum-point argument.
- The viscosity satisfies $\epsilon \ge 0$ (covering both the second-order case $\epsilon > 0$ and the first-order case $\epsilon = 0$), and $d \ge 0$ includes $d = 0$.

Vacuity checks:
- Because $u$ is bundled as `SmoothPeriodic d` (`ContDiff ℝ ∞`), both `partialDeriv i u` and `partialDeriv i (partialDeriv i u)` are genuine classical derivatives everywhere and never default to $0$ from non-differentiability.
- Because $V$ is continuous and $\mathbb{Z}^d$-periodic on the nonempty space `EuclideanSpace ℝ (Fin d)`, `Set.range V` equals the image of the compact cube $[0, 1]^d$, hence is nonempty and bounded above for every $d \ge 0$; thus `sSup (Set.range V)` is always the genuine supremum of $V$.
- The hypotheses are satisfiable for every $d \ge 0$ and $\epsilon \ge 0$ (for example, $u = 0$, $m = 1$, $V = c$, $F = 0$, $\overline{H} = c$). For $d = 0$, the coordinate sums are empty ($0$), the equation reduces to $V(0) = F(m(0)) + \overline{H}$, and $\overline{H} \le V(0)$ holds non-vacuously.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.StationaryExistence.FirstOrderEnergy`

**Lean:** `MFG.StationaryExistence.ergodicConstant_le_sSup`, in `MFG.StationaryExistence.FirstOrderEnergy`

```lean
MFG.StationaryExistence.ergodicConstant_le_sSup {d : ℕ} {ε Hbar : ℝ} (hε : 0 ≤ ε)
  (V u m : AnalysisBase.Domains.SmoothPeriodic d) (F : ℝ → ℝ)
  (hm_pos : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m.toFun x) (hF_nonneg : ∀ s > 0, 0 ≤ F s)
  (hHJ :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      -ε *
              ∑ i,
                AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u.toFun)
                  x +
            1 / 2 * ∑ i, AnalysisBase.Domains.partialDeriv i u.toFun x ^ 2 +
          V.toFun x =
        F (m.toFun x) + Hbar) :
  Hbar ≤ sSup (Set.range V.toFun)
```

**Proof record:** [[Stationary-MFG-Ergodic-Constant-Upper-Bound.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
<!-- generated:end -->
