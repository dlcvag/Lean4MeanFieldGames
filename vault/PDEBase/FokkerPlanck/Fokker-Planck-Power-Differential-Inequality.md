---
type: "theorem"
title: "Differential inequality for powers of a Fokker–Planck solution"
summary: "For a positive periodic classical solution of m_t + div(b m) = Δm, β > 1 and conjugate 1 ≤ p, q ≤ ∞, d/dt ∫ m^β ≤ (β(β-1)/2) ‖|b|²‖_{L^p} ‖m^β‖_{L^q} - (2(β-1)/β) ∫ |D(m^(β/2))|² (GPV Proposition 4.12)."
tags: ["pde", "fokker-planck", "lp-spaces"]
aliases: []
lean: ["PDEBase.FokkerPlanck.fokker_planck_power_diff_ineq", "PDEBase.FokkerPlanck.fokker_planck_power_diff_ineq_one_top", "PDEBase.FokkerPlanck.fokker_planck_power_diff_ineq_top_one"]
challenge: "Challenges.PDEBase.FokkerPlanck.PowerIteration"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, $T > 0$, $\beta > 1$, and $1 \le p, q \le \infty$ with $\frac1p + \frac1q = 1$. Let $m > 0$ and $b$ be as in [[Fokker-Planck-Power-Identity]], and $Q = (0, 1]^d$ ([[Torus-Measure]]). Then for every $t \in [0, T]$, with the time derivative taken within $[0, T]$,
$$
\frac{d}{dt}\int_Q m(x, t)^\beta\,dx \le \frac{\beta(\beta - 1)}{2}\,\bigl\|\,\|b(\cdot, t)\|^2\bigr\|_{L^p(Q)}\,\bigl\|m(\cdot, t)^\beta\bigr\|_{L^q(Q)} - \frac{2(\beta - 1)}{\beta}\int_Q \bigl\|\nabla_x\bigl(m(x, t)^{\beta/2}\bigr)\bigr\|^2dx.
$$
For $1 < p, q < \infty$ the norms are $\bigl(\int_Q \|b(x, t)\|^{2p}dx\bigr)^{1/p}$ and $\bigl(\int_Q m(x, t)^{\beta q}dx\bigr)^{1/q}$; for $(p, q) = (1, \infty)$ and $(\infty, 1)$ the $L^1$ norm is $\int_Q$ of the (nonnegative) function and the $L^\infty$ norm is the essential supremum over $Q$ for Lebesgue measure.

Periodicity in $x$ is integer-lattice periodicity, and coordinate derivatives are classical ([[Smooth-Periodic-Function]]).

## Why it matters

It bounds the growth of $\int m^\beta$ by a norm of the drift, keeping half of the dissipation. GPV iterate it, with [[Fokker-Planck-Power-Sobolev-Interpolation]], to get polynomial bounds on $L^\beta$ norms of the density in terms of $\| |b|^2 \|_{L^p}$, used for subquadratic mean-field games.

## Proof idea

Start from [[Fokker-Planck-Power-Identity]]. By Cauchy–Schwarz and Young, $m^{\beta-1}\langle\nabla m, b\rangle \le \frac12\|b\|^2 m^\beta + \frac12 m^{\beta-2}\|\nabla m\|^2$, and $\frac{\beta(\beta-1)}{2}m^{\beta-2}\|\nabla m\|^2 = \frac{2(\beta-1)}{\beta}\|\nabla m^{\beta/2}\|^2$, so half of the dissipation absorbs the gradient term. Hölder's inequality with exponents $p, q$ bounds $\int_Q \|b\|^2 m^\beta$.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §4.4.2, Proposition 4.12 and its proof, printed pp. 41–42.
2. Differences from the source:
   - The book states the inequality with unspecified nonnegative constants $C$ and $c$; the Lean gives them: $C = \frac{\beta(\beta-1)}{2}$, $c = \frac{2(\beta-1)}{\beta}$.
   - The book allows $1 \le p, q \le \infty$. The Lean has one theorem for $1 < p, q < \infty$ (real exponents, `fokker_planck_power_diff_ineq`) and one for each endpoint pair: `fokker_planck_power_diff_ineq_one_top` for $(p, q) = (1, \infty)$ and `fokker_planck_power_diff_ineq_top_one` for $(\infty, 1)$, with the same constants. In those, the $L^\infty$ norm is Mathlib's `eLpNorm · ⊤` on the cell (the essential supremum), converted to a real number; it is finite because the function is continuous and periodic. The endpoint proofs replace Hölder's inequality by $\int f g \le \|f\|_{L^1}\|g\|_{L^\infty}$.
   - $\| b^2\|_{L^p}$ is written $(\int_Q \|b\|^{2p})^{1/p}$ (as $((\|b\|^2)^p)$ in Lean) and $\|m^\beta\|_{L^q}$ as $(\int_Q m^{\beta q})^{1/q}$.
   - Regularity and the torus model are as in [[Fokker-Planck-Power-Identity]].
3. Vacuity check: as in [[Fokker-Planck-Power-Identity]], all derivatives are genuine and all integrands continuous on the bounded cell, so no junk value enters; the time derivative is of a $C^1$ function. Satisfiable by $m = 1$, $b = 0$ and by the heat-equation example, where the right side is strictly negative.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.PowerIteration`

**Lean:** `PDEBase.FokkerPlanck.fokker_planck_power_diff_ineq`, in `PDEBase.FokkerPlanck.PowerIteration`

```lean
PDEBase.FokkerPlanck.fokker_planck_power_diff_ineq {d : ℕ} {T β p q : ℝ} (hT : 0 < T) (hβ : 1 < β)
  (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
  {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
  (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
  (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 fun x => m (x, t))
  (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => m (x, t))
  (hm_pos : ∀ (x : EuclideanSpace ℝ (Fin d)), ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
  (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
  (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => b (x, t))
  (hpde :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Icc 0 T,
        derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
            ∑ i, AnalysisBase.Domains.partialDeriv i (fun y => (b (y, t)).ofLp i * m (y, t)) x =
          ∑ i,
            AnalysisBase.Domains.partialDeriv i
              (AnalysisBase.Domains.partialDeriv i fun y => m (y, t)) x)
  (t : ℝ) :
  t ∈ Set.Icc 0 T →
    derivWithin
        (fun s =>
          ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ β)
        (Set.Icc 0 T) t ≤
      β * (β - 1) / 2 *
            (∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
                (‖b (x, t)‖ ^ 2) ^ p) ^
              (1 / p) *
          (∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
              (m (x, t) ^ β) ^ q) ^
            (1 / q) -
        2 * (β - 1) / β *
          ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
            ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2
```

**Proof record:** [[Fokker-Planck-Power-Differential-Inequality.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
