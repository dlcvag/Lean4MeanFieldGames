---
type: "theorem"
title: "Relative isoperimetric inequality on Euclidean balls"
summary: "In dimension d >= 2, there is C_2 > 0 depending only on d such that for every open ball B(x, r) and Borel set S, min(|B cap S|, |B setminus S|)^{1 - 1/d} <= 2 C_2 V_{B(x, r)}(1_S)."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.relative_isoperimetric_inequality"]
challenge: "Challenges.AnalysisBase.BoundedVariation.IsoperimetricInequalities"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ satisfy $d \ge 2$, let $E = \mathbb{R}^d$ carry its Euclidean norm, Borel $\sigma$-algebra, and Lebesgue measure $\mathcal{L}^d$, and for an open set $\Omega \subseteq E$ let $V_\Omega$ denote the variational supremum from [[Bounded-Variation]]. For $x \in E$ and $r > 0$, write $B(x, r) = \{y \in E : \|y - x\| < r\}$ for the open Euclidean ball, and for $S \subseteq E$ let $\mathbf{1}_S : E \to \mathbb{R}$ denote its characteristic function. There exists a real constant $C_2 > 0$, depending only on $d$, such that for every $x \in E$, every $r > 0$, and every Borel measurable set $S \subseteq E$,
$$\min\bigl\{\mathcal{L}^d(B(x, r) \cap S), \, \mathcal{L}^d(B(x, r) \setminus S)\bigr\}^{1 - 1/d} \le 2 C_2 \, V_{B(x, r)}(\mathbf{1}_S)$$
in $[0, \infty]$.

## Why it matters

The relative isoperimetric inequality bounds how much a set $S$ and its complement can simultaneously occupy an open ball without creating perimeter inside that ball; it drives density estimates at the reduced boundary and De Giorgi truncation arguments.

## Proof idea

If $V_{B(x, r)}(\mathbf{1}_S) = \infty$, the right-hand side is $\infty$ (since $2 C_2 > 0$) and the bound is immediate. When $V_{B(x, r)}(\mathbf{1}_S) < \infty$, applying the BV Poincaré inequality on $B(x, r)$ ([[BV-Poincare-Ball]]) to $u = \mathbf{1}_S$ bounds $\|\mathbf{1}_S - a\|_{L^{d/(d-1)}(B(x, r))} \le C_2 V_{B(x, r)}(\mathbf{1}_S)$, where $a$ is the average of $\mathbf{1}_S$ on $B(x, r)$; splitting into $a \le 1/2$ (where $|\mathbf{1}_S - a| \ge 1/2$ on $B(x, r) \cap S$) and $a > 1/2$ (where $|\mathbf{1}_S - a| \ge 1/2$ on $B(x, r) \setminus S$) gives the factor of $2$.

## Fidelity

Evans and Gariepy (2015), Section 5.6.2, Theorem 5.11(ii), printed p. 217, writes $\min\{\mathcal{L}^n(B(x, r) \cap E), \mathcal{L}^n(B(x, r) - E)\}^{1 - 1/n} \le 2 C_2 \|\partial E\|(B^0(x, r))$ for a bounded set $E$ of finite perimeter in $\mathbb{R}^n$, where $B(x, r)$ is the closed ball and $B^0(x, r)$ its open interior. In Lean: (1) $d \ge 2$ (`hd : 2 ≤ d`) is explicit; (2) $C_2 > 0$ is existentially quantified rather than referencing the named Poincaré constant from Theorem 5.10(ii); (3) neither boundedness nor finite perimeter of $S$ is assumed, since in $[0, \infty]$ the case $V_{B(x, r)}(\mathbf{1}_S) = \infty$ holds automatically via `ENNReal.ofReal (2 * C₂) * ⊤ = ⊤`; and (4) the open ball `Metric.ball x r` is used on both sides (matching $B^0(x, r)$ on the right-hand side, and having the same Lebesgue measure as the closed ball on the left-hand side), with Borel measurability `MeasurableSet S` and perimeter written via `variation` from [[Bounded-Variation]].

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.IsoperimetricInequalities`

**Lean:** `AnalysisBase.BoundedVariation.relative_isoperimetric_inequality`, in `AnalysisBase.BoundedVariation.IsoperimetricInequalities`

```lean
AnalysisBase.BoundedVariation.relative_isoperimetric_inequality {d : ℕ} (hd : 2 ≤ d) :
  ∃ C₂,
    0 < C₂ ∧
      ∀ (x : AnalysisBase.BoundedVariation.E d) {r : ℝ},
        0 < r →
          ∀ (S : Set (AnalysisBase.BoundedVariation.E d)),
            MeasurableSet S →
              min (MeasureTheory.volume (Metric.ball x r ∩ S))
                    (MeasureTheory.volume (Metric.ball x r \ S)) ^
                  (1 - 1 / ↑d) ≤
                ENNReal.ofReal (2 * C₂) *
                  AnalysisBase.BoundedVariation.variation (Metric.ball x r) (S.indicator fun x => 1)
```

**Proof record:** [[Relative-Isoperimetric-Inequality.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
