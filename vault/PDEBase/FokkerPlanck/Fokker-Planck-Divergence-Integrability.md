---
type: "theorem"
title: "Integrability of Fokker–Planck solutions from a bound on the divergence of the drift"
summary: "For d > 2 and 1 ≤ r < d/(d-2), a positive periodic classical Fokker–Planck solution with unit initial mass, bounded initial datum, ∫∫ |div b|² m ≤ C and a Sobolev inequality satisfies sup_t ∫ m(·, t)^r ≤ C_r, with C_r independent of m and b (GPV Theorem 4.11, d > 2)."
tags: ["pde", "fokker-planck", "lp-spaces"]
aliases: []
lean: ["PDEBase.FokkerPlanck.fokker_planck_divergence_bound"]
challenge: "Challenges.PDEBase.FokkerPlanck.DivergenceBound"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ with $d > 2$, $2^* = \frac{2d}{d-2}$, $T > 0$, $1 \le r < \frac{d}{d-2}$, and $C_{\mathrm{div}}, M_0, C_S > 0$. Let $Q = (0, 1]^d$ ([[Torus-Measure]]). Then there is $C_r > 0$ such that the following holds for all $m$ and $b$. Suppose $m > 0$ and $b$ are as in [[Fokker-Planck-Divergence-Power-Identity]] ($C^{2,1}$, periodic, a classical solution of $\partial_t m + \operatorname{div}(b m) = \Delta m$ on $\mathbb{R}^d \times [0, T]$), and

1. $\int_Q m(x, 0)\,dx = 1$ and $m(x, 0) \le M_0$ for every $x$;
2. $\int_{(0, T]}\int_Q \bigl(\sum_i \partial_{x_i} b_i(x, s)\bigr)^2 m(x, s)\,dx\,ds \le C_{\mathrm{div}}$;
3. for every $\beta \in (0, \frac{2}{d-2})$ and $t \in [0, T]$, with $f = m(\cdot, t)^{(\beta+1)/2}$,
$$
\Bigl(\int_Q f^{2^*}\,dx\Bigr)^{2/2^*} \le C_S\Bigl(\int_Q \|\nabla f\|^2\,dx + 1\Bigr).
$$

Then $\int_Q m(x, t)^r\,dx \le C_r$ for every $t \in [0, T]$.

Periodicity in $x$ is integer-lattice periodicity, and coordinate derivatives are classical ([[Smooth-Periodic-Function]]).

## Why it matters

A bound on $|\operatorname{div} b|^2$ in $L^1(m)$ is what the mean-field game structure provides for the optimal drift, and this theorem turns it into $L^\infty(0, T; L^r)$ integrability of the density for every $r$ below $\frac{d}{d-2} = \frac{2^*}{2}$, the first step towards regularity of the Fokker–Planck equation in a mean-field game.

## Proof idea

Set $\beta_0 = 0$ and $\beta_{n+1} = \frac{2}{d}(\beta_n + 1)$, an increasing sequence with limit $\frac{2}{d-2}$; since $r < \frac{d}{d-2} = 1 + \frac{2}{d-2}$, some $n$ has $r \le 1 + \beta_n$. Mass conservation gives $\int_Q m(\cdot, t) = 1$, the step $n = 0$. Each step is [[Fokker-Planck-Divergence-Bound-Step]], with $\int_Q m(x, 0)^{\beta_{n+1}+1} \le M_0^{\beta_{n+1}+1}$ from hypothesis 1 and hypothesis 3 at $\beta = \beta_{n+1}$. Finally $\int_Q m^r \le 1 + \int_Q m^{1+\beta_n}$ since $Q$ has unit measure.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §4.4.1, Theorem 4.11, part 1 ($d > 2$), statement and proof on printed pp. 39–40, with (4.12) and Proposition 4.10.
2. Differences from the source:
   - **Only the case $d > 2$ is formalized.** Part 2 of Theorem 4.11 ($d \le 2$, every $r < \infty$) is not stated.
   - **The Sobolev–Poincaré inequality is a hypothesis** (hypothesis 3), the form in which the book uses Proposition 4.10 for $f = m^{(\beta+1)/2}$ with $\int f^{2/(\beta+1)} = 1$; Proposition 4.10 is not proved here.
   - The book's constant "depends only on $\tilde C$, $r$ and the dimension $d$"; its proof also uses $\int m^{\beta+1}(x, 0)$ and the horizon. The Lean's $C_r$ depends on $d, T, r, C_{\mathrm{div}}, M_0, C_S$, with the initial datum controlled by the pointwise bound $M_0$, and is chosen before $m$ and $b$.
   - The book states $\|m\|_{L^\infty([0, T], L^r(\mathbb{T}^d))} \le C_r$; the Lean bounds $\int_Q m^r$, which is the $r$-th power of that norm, with a different constant.
   - The book's (4.12) is a strict bound on $\int_0^T\int|\operatorname{div} b|^2 m$; the Lean uses $\le$. Regularity is $C^{2,1}$ for $m$ and $C^1$ for $b$ in place of $C^\infty$; the torus is modelled by periodic functions on $\mathbb{R}^d$ and the unit cell.
3. Vacuity check: all derivatives are genuine ($m(\cdot, t) > 0$ is $C^2$, $b$ is $C^1$), and all integrals are of continuous functions over bounded sets, so no junk value $0$ enters. The hypotheses are satisfiable together: $m = 1$, $b = 0$ satisfy them when $M_0 \ge 1$ and $C_S \ge 1$; and the conclusion, with $C_r$ chosen before $m$, is a genuine uniform bound.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.DivergenceBound`

**Lean:** `PDEBase.FokkerPlanck.fokker_planck_divergence_bound`, in `PDEBase.FokkerPlanck.DivergenceBound`

```lean
PDEBase.FokkerPlanck.fokker_planck_divergence_bound {d : ℕ} {T r C_div M₀ C_S : ℝ} (hd : 2 < ↑d)
  (hT : 0 < T) (hr1 : 1 ≤ r) (hr2 : r < ↑d / (↑d - 2)) (hCdiv : 0 < C_div) (hM₀ : 0 < M₀)
  (hCS : 0 < C_S) :
  ∃ C_r,
    0 < C_r ∧
      ∀ {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
        {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)},
        ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T) →
          (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 fun x => m (x, t)) →
            (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => m (x, t)) →
              (∀ (x : EuclideanSpace ℝ (Fin d)), ∀ t ∈ Set.Icc 0 T, 0 < m (x, t)) →
                ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T) →
                  (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => b (x, t)) →
                    (∀ (x : EuclideanSpace ℝ (Fin d)),
                        ∀ t ∈ Set.Icc 0 T,
                          derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
                              ∑ i,
                                AnalysisBase.Domains.partialDeriv i
                                  (fun y => (b (y, t)).ofLp i * m (y, t)) x =
                            ∑ i,
                              AnalysisBase.Domains.partialDeriv i
                                (AnalysisBase.Domains.partialDeriv i fun y => m (y, t)) x) →
                      ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
                            m (x, 0) =
                          1 →
                        (∀ (x : EuclideanSpace ℝ (Fin d)), m (x, 0) ≤ M₀) →
                          ∫ (s : ℝ) in Set.Ioc 0 T,
                                ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                  AnalysisBase.Domains.euclideanCell d,
                                  (∑ i,
                                        AnalysisBase.Domains.partialDeriv i
                                          (fun y => (b (y, s)).ofLp i) x) ^
                                      2 *
                                    m (x, s) ≤
                              C_div →
                            (∀ (β : ℝ),
                                0 < β →
                                  β < 2 / (↑d - 2) →
                                    ∀ t ∈ Set.Icc 0 T,
                                      (∫ (x : EuclideanSpace ℝ (Fin d)) in
                                            AnalysisBase.Domains.euclideanCell d,
                                            (m (x, t) ^ ((β + 1) / 2)) ^ (2 * ↑d / (↑d - 2))) ^
                                          (2 / (2 * ↑d / (↑d - 2))) ≤
                                        C_S *
                                          ((∫ (x : EuclideanSpace ℝ (Fin d)) in
                                              AnalysisBase.Domains.euclideanCell d,
                                              ‖gradient (fun y => m (y, t) ^ ((β + 1) / 2)) x‖ ^
                                                2) +
                                            1)) →
                              ∀ t ∈ Set.Icc 0 T,
                                ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                    AnalysisBase.Domains.euclideanCell d, m (x, t) ^ r ≤
                                  C_r
```

**Proof record:** [[Fokker-Planck-Divergence-Integrability.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
