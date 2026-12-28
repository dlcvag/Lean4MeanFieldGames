---
type: "theorem"
title: "Global Cauchy–Lipschitz–Picard theorem in a Banach space"
summary: "An autonomous globally Lipschitz ODE on a real Banach space has a unique global $C^1$ solution on $[0, +\\infty)$ for every initial condition."
tags: ["analysis", "ode", "banach-spaces", "cauchy-lipschitz"]
aliases: []
lean: ["AnalysisBase.TimeSpaces.exists_unique_global_cauchy_lipschitz"]
challenge: "Challenges.AnalysisBase.TimeSpaces.CauchyLipschitz"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real Banach space and let $F : E \to E$ be globally $L$-Lipschitz (so that $\Vert F(u) - F(v) \Vert \le L \Vert u - v \Vert$ for all $u, v \in E$). For every initial datum $u_0 \in E$, there exists a function $u : \mathbb{R} \to E$ that is $C^1$ on $[0, +\infty)$ and satisfies $u(0) = u_0$ and
$$
u'(t) = F(u(t)) \qquad \text{within } [0, +\infty) \text{ for all } t \in [0, +\infty).
$$
Moreover, if $v : \mathbb{R} \to E$ satisfies $v(0) = u_0$ and $v'(t) = F(v(t))$ within $[0, +\infty)$ for all $t \in [0, +\infty)$, then $v(t) = u(t)$ for all $t \in [0, +\infty)$.

## Why it matters

Global well-posedness of autonomous Lipschitz ODEs in Banach spaces is the foundation of Hille–Yosida semigroup theory (via Yosida approximations) and of characteristic flows for transport and Hamilton–Jacobi equations.

## Proof idea

Iterate Mathlib's local Picard–Lindelöf existence theorem (`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`) with uniform step $\delta = (L + 1)^{-1}$ to build coherent solutions on $[0, (n + 1)\delta]$, glue them into a global solution on $[0, +\infty)$, and deduce uniqueness on $[0, +\infty)$ from `ODE_solution_unique`.

## Fidelity

This is Brezis (2011), §7.2, Theorem 7.3 (*Cauchy, Lipschitz, Picard*), printed pp. 184–185. Because Lean functions `u : ℝ → E` are total on `ℝ`, uniqueness is expressed as `EqOn v u (Ici 0)` rather than equality on all of `ℝ`, and the ODE is stated using `HasDerivWithinAt u (F (u t)) (Ici 0) t` (right derivative at $t = 0$, two-sided derivative at $t > 0$) together with `ContDiffOn ℝ 1 u (Ici 0)`.

Vacuity check: `HasDerivWithinAt` certifies genuine differentiability rather than totalized `deriv`; any Banach space with a bounded linear operator (or $F = 0$) satisfies all hypotheses.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.TimeSpaces.CauchyLipschitz`

**Lean:** `AnalysisBase.TimeSpaces.exists_unique_global_cauchy_lipschitz`, in `AnalysisBase.TimeSpaces.CauchyLipschitz`

```lean
AnalysisBase.TimeSpaces.exists_unique_global_cauchy_lipschitz.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : E → E} {L : NNReal}
  (hF : LipschitzWith L F) (u₀ : E) :
  ∃ u,
    ContDiffOn ℝ 1 u (Set.Ici 0) ∧
      u 0 = u₀ ∧
        (∀ t ∈ Set.Ici 0, HasDerivWithinAt u (F (u t)) (Set.Ici 0) t) ∧
          ∀ (v : ℝ → E),
            v 0 = u₀ →
              (∀ t ∈ Set.Ici 0, HasDerivWithinAt v (F (v t)) (Set.Ici 0) t) →
                Set.EqOn v u (Set.Ici 0)
```

**Proof record:** [[Global-Cauchy-Lipschitz.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
