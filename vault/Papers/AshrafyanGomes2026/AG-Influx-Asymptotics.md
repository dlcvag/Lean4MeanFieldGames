---
type: "theorem"
title: "Small-radius asymptotics of the influx (Lemma 3.1)"
summary: "Under local $C^{1,\\alpha}$ regularity of the velocity and Lipschitz regularity of the density, the influx through a circle of radius $r$ is $r^2m(x)$ times the angular integral, up to $O(r^{2+\\alpha})$, uniformly on compact sets."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.influx_smallRadius"]
challenge: "Challenges.Papers.AshrafyanGomes2026.MainTheorems"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega\subseteq\mathbb{R}^2$ be open, $0< \alpha\le1$, $v:\mathbb{R}^2\to\mathbb{R}^2$ and $m:\mathbb{R}^2\to\mathbb{R}$ satisfying [[AG-Local-Regularity|Assumption A1]] (the structure LocalRegularity):
- $v$ is $C^1$ on $\Omega$, and on every compact $K\subseteq\Omega$ its derivative $Dv$ is $\alpha$-Hölder;
- on every compact $K\subseteq\Omega$, $m$ is Lipschitz;
- $m\ge0$ on $\Omega$.

**(i)** Let $K\subseteq\Omega$ be compact and $\rho>0$ such that the closed (sup-norm) $\rho$-neighbourhood of $K$ lies in $\Omega$. Then there is $C$ with
$$\bigl|F_r(x)-r^2\,m(x)\int_0^{2\pi}(e(\theta)^\top Dv(x)e(\theta))^-d\theta\bigr|\le C\,r^{2+\alpha}\qquad\text{for all }x\in K,\ 0< r< \rho,$$
with the [[AG-Influx|influx $F_r$]] and the [[AG-Influx-Density|angular integral]].

**(ii)** For every $x\in\Omega$, as $r\downarrow0$,
$$\frac{F_r(x)}{\pi r^2}\longrightarrow\frac{m(x)}{\pi}\int_0^{2\pi}(e(\theta)^\top Dv(x)e(\theta))^-d\theta .$$

## Why it matters

It justifies the local collision intensity $\mathcal C=\frac{m^2}{\pi}I(A)$ as the limit of the collision rate per unit area, where $I(A)$ is the [[AG-Collision-Integral|collision integral]] of $A=\operatorname{sym}Dv$; every later result computes that quantity.

## Proof idea

As in the paper (l. 454–494): a first-order Taylor expansion of $v$ with an $\alpha$-Hölder remainder, the fact that $s\mapsto s^+$ is $1$-Lipschitz (so the remainder contributes $O(r^{1+\alpha})$ to the integrand), the Lipschitz bound on $m$ (which replaces $m(x+re)$ by $m(x)$ at a cost $O(r)$), and integration over $\theta\in[0,2\pi]$ with the factor $r$ from $ds$. Part (ii) follows from (i) with $K=\{x\}$, any admissible $\rho$ (which exists since $\Omega$ is open), and division by $\pi r^2$.

## Fidelity

Lemma 3.1, `lem:Fr_asymptotics` (l. 443–484), Assumption A1 `ass:local_regularity` (l. 424–434). Differences, all from CONVENTIONS ("Lemma 3.1", proposed 5 December 2026):

- **Radius range.** The paper's uniformity range is $0<r<\rho_K=\operatorname{dist}(K,\partial\Omega)/2$. The Lean takes any $\rho>0$ whose closed sup-norm neighbourhood of $K$ lies in $\Omega$. $\rho_K$ is such a radius, so the Lean is at least as strong, and it covers $\Omega=\mathbb{R}^2$.
- **A1 on compact sets.** A1 is read as $v\in C^1(\Omega)$ with $Dv$ Hölder and $m$ Lipschitz on every compact subset; $m\ge0$ is a hypothesis but is not used.
- **Circle.** The influx is the parametrized integral, Euclidean, in $\mathbb{R}\times\mathbb{R}$ (see [[AG-Influx]]).
- **$C$.** The constant depends on $K,\rho,m,v$ and $\alpha$, as in the paper's $O(r^{2+\alpha})$.
- Part (ii) is the limit in the paper's displayed consequence; the paper does not state it as a separate result.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.MainTheorems`

**Lean:** `CrowdCollision.influx_smallRadius`, in `Papers.AshrafyanGomes2026.Headline`

```lean
CrowdCollision.influx_smallRadius {Ω : Set (ℝ × ℝ)} {m : ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℝ × ℝ} {α : NNReal}
  (hΩ : IsOpen Ω) (hA1 : CrowdCollision.LocalRegularity Ω m v α) :
  (∀ K ⊆ Ω,
      IsCompact K →
        ∀ (ρ : ℝ),
          0 < ρ →
            Metric.cthickening ρ K ⊆ Ω →
              ∃ C,
                ∀ x ∈ K,
                  ∀ (r : ℝ),
                    0 < r →
                      r < ρ →
                        |CrowdCollision.influx m v x r -
                              r ^ 2 * m x * CrowdCollision.influxDensity v x| ≤
                          C * r ^ (2 + ↑α)) ∧
    ∀ x ∈ Ω,
      Filter.Tendsto (fun r => CrowdCollision.influx m v x r / (Real.pi * r ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (m x / Real.pi * CrowdCollision.influxDensity v x))
```

**Proof record:** [[AG-Influx-Asymptotics.proof]]

## Lean dependencies

- [[AG-Influx]]
- [[AG-Influx-Density]]
- [[AG-Local-Regularity]]
<!-- generated:end -->
