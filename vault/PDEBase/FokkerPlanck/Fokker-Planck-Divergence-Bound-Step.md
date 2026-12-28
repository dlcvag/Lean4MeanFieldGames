---
type: "theorem"
title: "One step of the divergence iteration for the Fokker–Planck equation"
summary: "For d > 2 and β_{n+1} = (2/d)(β_n + 1), a uniform bound on ∫ m^(β_n+1), a bound on the initial ∫ m^(β_{n+1}+1), a bound on ∫∫ |div b|² m and a Sobolev inequality give a uniform bound on ∫ m(·, t)^(β_{n+1}+1), with a constant independent of m and b."
tags: ["pde", "fokker-planck", "lp-spaces"]
aliases: []
lean: ["PDEBase.FokkerPlanck.fokker_planck_divergence_bound_step"]
challenge: "Challenges.PDEBase.FokkerPlanck.DivergenceBound"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ with $d > 2$, $2^* = \frac{2d}{d-2}$, $T > 0$, $\beta_n \ge 0$, $\beta_{n+1} = \frac{2}{d}(\beta_n + 1)$, and $M_n, C_{\mathrm{div}}, M_0, C_S > 0$. Let $Q = (0, 1]^d$ ([[Torus-Measure]]). Then there is $M_{n+1} > 0$ such that the following holds for all $m$ and $b$. Suppose $m > 0$ and $b$ are as in [[Fokker-Planck-Divergence-Power-Identity]] ($C^{2,1}$, periodic, a classical solution of $\partial_t m + \operatorname{div}(b m) = \Delta m$ on $\mathbb{R}^d \times [0, T]$), and

1. $\int_Q m(x, t)^{\beta_n+1}\,dx \le M_n$ for every $t \in [0, T]$;
2. $\int_Q m(x, 0)^{\beta_{n+1}+1}\,dx \le M_0$;
3. $\int_{(0, T]}\int_Q \bigl(\sum_i \partial_{x_i} b_i(x, s)\bigr)^2 m(x, s)\,dx\,ds \le C_{\mathrm{div}}$;
4. for every $t \in [0, T]$, with $f = m(\cdot, t)^{(\beta_{n+1}+1)/2}$,
$$
\Bigl(\int_Q f^{2^*}\,dx\Bigr)^{2/2^*} \le C_S\Bigl(\int_Q \|\nabla f\|^2\,dx + 1\Bigr).
$$

Then $\int_Q m(x, t)^{\beta_{n+1}+1}\,dx \le M_{n+1}$ for every $t \in [0, T]$.

Periodicity in $x$ is integer-lattice periodicity, and coordinate derivatives are classical ([[Smooth-Periodic-Function]]).

## Why it matters

It is the induction step of [[Fokker-Planck-Divergence-Integrability]], stated with the constant chosen before the solution, so that the bound depends only on the data $d, T, \beta_n, M_n, C_{\mathrm{div}}, M_0, C_S$.

## Proof idea

Integrate [[Fokker-Planck-Divergence-Power-Identity]] with $\beta = \beta_{n+1}$ on $[0, \tau]$. Bound the divergence term by Cauchy–Schwarz and Young: $|\int (\operatorname{div} b)\, m^{\beta+1}| \le C_\delta\int|\operatorname{div} b|^2 m + \delta\int m^{2\beta+1}$ (GPV (4.16)). By [[Fokker-Planck-Divergence-Holder-Step]] and hypothesis 1, $\int m^{2\beta_{n+1}+1} \le M_n^{2/d}\,\|f\|_{L^{2^*}}^2$, and by hypothesis 4 this is at most $M_n^{2/d} C_S(\int\|\nabla f\|^2 + 1)$. Choosing $\delta$ small, the gradient term is absorbed by the dissipation $\frac{4\beta}{\beta+1}\int\int\|\nabla f\|^2$, and what remains is bounded by $M_0$, $C_\delta C_{\mathrm{div}}$ and $\delta M_n^{2/d} C_S T$.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §4.4.1, proof of Theorem 4.11, case $d > 2$: (4.14)–(4.17) and the conclusion of the induction step, printed pp. 39–40.
2. Differences from the source:
   - **The Sobolev–Poincaré inequality is a hypothesis.** The book applies Proposition 4.10 to $f = m^{(\beta_{n+1}+1)/2}$, with $\int_{\mathbb{T}^d} f^r = \int m = 1$ for $r = 2/(\beta_{n+1}+1)$, to get $\|f\|_{L^{2^*}}^2 \le C + C\int|Df|^2$. The Lean assumes exactly this consequence, hypothesis 4, with a constant $C_S$; it does not prove Proposition 4.10 and does not use the unit mass.
   - The book's constants are implicit and its induction keeps $\int m^{\beta_{n+1}+1}(x, 0)$ on the right-hand side; the Lean makes this a hypothesis with bound $M_0$ and quantifies $M_{n+1}$ before $m$ and $b$, so it depends only on $d, T, \beta_n, M_n, C_{\mathrm{div}}, M_0, C_S$.
   - The book's (4.12) is $\int_0^T\int_{\mathbb{T}^d}|\operatorname{div} b|^2 m < \tilde C$; the Lean has $\le C_{\mathrm{div}}$ over $(0, T] \times Q$. Regularity is $C^{2,1}$ for $m$ and $C^1$ for $b$ instead of $C^\infty$, with $m > 0$ as in the book.
   - The book also derives a bound on $\int_0^\tau \|m\|^{\beta_{n+1}+1}_{L^{q_n}}$; the Lean keeps only the bound on $\int m^{\beta_{n+1}+1}$ needed for the induction.
3. Vacuity check: as in [[Fokker-Planck-Divergence-Power-Identity]], all derivatives are genuine and all space integrals are of continuous functions over the bounded cell $Q$. The double integral in hypothesis 3 is of a function that is continuous in $(x, s)$ on $\mathbb{R}^d \times [0, T]$, hence integrable on $(0, T] \times Q$, so it is not Lean's junk value $0$. The hypotheses are satisfiable together: $m = 1$, $b = 0$ satisfy 1–4 when $M_n \ge 1$, $M_0 \ge 1$ and $C_S \ge 1$, for any $C_{\mathrm{div}} > 0$; the conclusion is a genuine bound, with $M_{n+1}$ chosen before $m$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.DivergenceBound`

**Lean:** `PDEBase.FokkerPlanck.fokker_planck_divergence_bound_step`, in `PDEBase.FokkerPlanck.DivergenceBound`

```lean
PDEBase.FokkerPlanck.fokker_planck_divergence_bound_step {d : ℕ} {T βn βnext M_n C_div M₀ C_S : ℝ}
  (hd : 2 < ↑d) (hT : 0 < T) (hβn : 0 ≤ βn) (hβnext : βnext = 2 / ↑d * (βn + 1)) (hMn : 0 < M_n)
  (hCdiv : 0 < C_div) (hM₀ : 0 < M₀) (hCS : 0 < C_S) :
  ∃ M_next,
    0 < M_next ∧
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
                      (∀ t ∈ Set.Icc 0 T,
                          ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
                              m (x, t) ^ (βn + 1) ≤
                            M_n) →
                        ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
                              m (x, 0) ^ (βnext + 1) ≤
                            M₀ →
                          ∫ (s : ℝ) in Set.Ioc 0 T,
                                ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                  AnalysisBase.Domains.euclideanCell d,
                                  (∑ i,
                                        AnalysisBase.Domains.partialDeriv i
                                          (fun y => (b (y, s)).ofLp i) x) ^
                                      2 *
                                    m (x, s) ≤
                              C_div →
                            (∀ t ∈ Set.Icc 0 T,
                                (∫ (x : EuclideanSpace ℝ (Fin d)) in
                                      AnalysisBase.Domains.euclideanCell d,
                                      (m (x, t) ^ ((βnext + 1) / 2)) ^ (2 * ↑d / (↑d - 2))) ^
                                    (2 / (2 * ↑d / (↑d - 2))) ≤
                                  C_S *
                                    ((∫ (x : EuclideanSpace ℝ (Fin d)) in
                                        AnalysisBase.Domains.euclideanCell d,
                                        ‖gradient (fun y => m (y, t) ^ ((βnext + 1) / 2)) x‖ ^ 2) +
                                      1)) →
                              ∀ t ∈ Set.Icc 0 T,
                                ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                    AnalysisBase.Domains.euclideanCell d, m (x, t) ^ (βnext + 1) ≤
                                  M_next
```

**Proof record:** [[Fokker-Planck-Divergence-Bound-Step.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
