---
type: "theorem"
title: "Comparison principle for first-order HJB equations on the cylinder"
summary: "A periodic C1 subsolution of a first-order terminal-value HJB equation on the torus cylinder that lies below a supersolution at terminal time remains below it on the whole interval."
tags: ["mfg", "uniqueness", "hjb", "comparison", "time-dependent"]
aliases: []
lean: ["MFG.Uniqueness.cylinder_firstOrder_hjb_comparison"]
challenge: "Challenges.MFG.Uniqueness.TimeDependentComparison"
sources: ["evansPartialDifferentialEquations2010", "GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d$ be a natural number, let $T \in \mathbb{R}$ with $T > 0$, let $H : (\mathbb{R} \times \mathbb{T}^d) \times \mathbb{R}^d \to \mathbb{R}$, and let $u_1, u_2$ be [[Cylinder-Test-Function|periodic $C^1$ cylinder test functions]]. Assume that:
- for every $t \in [0, T]$ and $x \in \mathbb{T}^d$,
$$
-\partial_t u_1(t, x) + H\bigl((t, x), D u_1(t, x)\bigr)
\le -\partial_t u_2(t, x) + H\bigl((t, x), D u_2(t, x)\bigr),
$$
where $\partial_t u_k$ and $D u_k = (\partial_1 u_k, \dots, \partial_d u_k)$ are the cylinder time and spatial derivatives of $u_k$;
- for every $x \in \mathbb{T}^d$, $u_1(T, x) \le u_2(T, x)$ on the cylinder.

Then $u_1(t, x) \le u_2(t, x)$ for every $t \in [0, T]$ and $x \in \mathbb{T}^d$.

## Why it matters

It establishes classical comparison on the periodic torus cylinder for first-order Hamilton–Jacobi–Bellman equations without any regularity or convexity hypotheses on $H$, immediately yielding [[Cylinder-First-Order-HJB-Unique]].

## Proof idea

Suppose for contradiction that $u_1(t_1, y_1) - u_2(t_1, y_1) = \varepsilon > 0$ at some $(t_1, y_1) \in [0, T] \times \mathbb{R}^d$. Subtract the linear barrier $\delta (T - t)$ with $\delta = \varepsilon / (2(T + 1)) > 0$ to form $w(t, y) = u_1(t, y) - u_2(t, y) - \delta(T - t)$. By spatial periodicity and compactness of $[0, T] \times [0, 1]^d$, $w$ attains a positive global maximum over $[0, T] \times \mathbb{R}^d$ at some $(t_0, y_0)$ with $t_0 < T$ (since $w(T, \cdot) \le 0$). Spatial criticality forces $D u_1(t_0, x_0) = D u_2(t_0, x_0)$, while the right-hand time slope on $[t_0, T]$ gives $\partial_t u_1(t_0, x_0) - \partial_t u_2(t_0, x_0) + \delta \le 0$, contradicting the differential inequality at $(t_0, x_0)$.

## Fidelity

Sources: Evans (2010), §10.2, Lemma, printed p. 586, and §10.3.3, Remark (iii), printed p. 597; first-order case of Gomes, Pimentel, and Voskanyan (2016), Chapter 3, §3.1, Proposition 3.1, printed p. 19.

In Lean, `hsub` is assumed on the closed interval `[0, T]` (though the proof only evaluates it at `t₀ < T`). The smooth linear barrier `δ (T - t)` avoids division by zero at `t = 0` (unlike the `δ / t` perturbation in Gomes–Pimentel–Voskanyan 2016, p. 19). Vacuity check: `C1PeriodicTest d` carries `ContDiff ℝ 1`, so `timeDeriv` and `spaceDeriv` are genuine Fréchet derivatives; no integrals appear; the hypotheses are satisfiable (e.g. $u_1 = u_2 = 0$, $H = 0$, $T = 1$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.TimeDependentComparison`

**Lean:** `MFG.Uniqueness.cylinder_firstOrder_hjb_comparison`, in `MFG.Uniqueness.TimeDependentComparison`

```lean
MFG.Uniqueness.cylinder_firstOrder_hjb_comparison {d : ℕ} {T : ℝ} (hT : 0 < T)
  (H : ℝ × UnitAddTorus (Fin d) → (Fin d → ℝ) → ℝ)
  (u₁ u₂ : AnalysisBase.Sobolev.Cylinder.C1PeriodicTest d)
  (hsub :
    ∀ t ∈ Set.Icc 0 T,
      ∀ (x : UnitAddTorus (Fin d)),
        (-u₁.timeDeriv (t, x) + H (t, x) fun i => u₁.spaceDeriv i (t, x)) ≤
          -u₂.timeDeriv (t, x) + H (t, x) fun i => u₂.spaceDeriv i (t, x))
  (hT_le : ∀ (x : UnitAddTorus (Fin d)), u₁.toCylinder (T, x) ≤ u₂.toCylinder (T, x)) (t : ℝ) :
  t ∈ Set.Icc 0 T → ∀ (x : UnitAddTorus (Fin d)), u₁.toCylinder (t, x) ≤ u₂.toCylinder (t, x)
```

**Proof record:** [[Cylinder-First-Order-HJB-Comparison.proof]]

## Lean dependencies

- [[Cylinder-Test-Function]]
<!-- generated:end -->
