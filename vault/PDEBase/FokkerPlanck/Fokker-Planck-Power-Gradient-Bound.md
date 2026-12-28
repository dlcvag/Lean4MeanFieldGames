---
type: "theorem"
title: "Gradient bound for powers of a Fokker–Planck solution"
summary: "For 0 < α < 1 there is C > 0, depending only on α, such that every positive periodic classical solution of m_t + div(b m) = Δm with unit initial mass satisfies ∫∫ |D(m^(α/2))|² ≤ C + C ∫∫ |b|² m^α (GPV Proposition 4.8, smooth form)."
tags: ["pde", "fokker-planck", "entropy"]
aliases: []
lean: ["PDEBase.FokkerPlanck.fokker_planck_power_gradient_bound"]
challenge: "Challenges.PDEBase.FokkerPlanck.IntegrabilityEstimates"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $0 < \alpha < 1$. There is $C > 0$ such that for every $d \in \mathbb{N}$, every $T > 0$ and all $m, b$ as in [[Fokker-Planck-Entropy-Dissipation]] ($m > 0$ and $b$ of class $C^1$ on $\mathbb{R}^d \times [0, T]$, $m(\cdot, t) \in C^2$, both periodic in $x$, solving $\partial_t m + \operatorname{div}(b m) = \Delta m$ classically on $\mathbb{R}^d \times [0, T]$) with $\int_Q m(x, 0)\,dx = 1$, where $Q = (0, 1]^d$ ([[Torus-Measure]]),
$$
\int_0^T\!\!\int_Q \bigl\|\nabla_x\bigl(m(x, t)^{\alpha/2}\bigr)\bigr\|^2\,dx\,dt \le C + C\int_0^T\!\!\int_Q \|b(x, t)\|^2\, m(x, t)^\alpha\,dx\,dt.
$$

Periodicity in $x$ is integer-lattice periodicity, and coordinate derivatives are classical ([[Smooth-Periodic-Function]]).

## Why it matters

The estimate holds with a constant independent of the solution, the dimension and the horizon, and so passes to limits. The book applies it to the Fokker–Planck equation started from a Dirac mass, approximated by smooth unit-mass solutions (Remark 4.9), where it gives regularity of the fundamental solution used in the adjoint method.

## Proof idea

Apply [[Fokker-Planck-Entropy-Dissipation]] with $\phi(z) = z^\alpha$ and integrate over $[0, T]$. Since $\phi'' < 0$, the dissipation has the good sign, and $\alpha(1-\alpha) m^{\alpha-2}\|Dm\|^2 = c_\alpha\|D m^{\alpha/2}\|^2$ with $c_\alpha = \frac{4(1-\alpha)}{\alpha}$. The drift term $\int m^{\alpha-1} b \cdot Dm$ is bounded by $\varepsilon\int\|D m^{\alpha/2}\|^2 + C_\varepsilon\int\|b\|^2 m^\alpha$ (Cauchy–Schwarz and Young). The boundary terms satisfy $0 \le \int_Q m^\alpha(\cdot, t) \le \int_Q(\alpha m + 1 - \alpha) = 1$ by the inequality $z^\alpha \le \alpha z + 1 - \alpha$ and conservation of mass. Choose $\varepsilon$ small.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §4.3, Proposition 4.8 and its proof, printed pp. 37–38, in the smooth form that Remark 4.9 uses to justify it.
2. Differences from the source:
   - **The setting is the smooth one of Remark 4.9, not the Dirac initial datum.** The book states Proposition 4.8 for the solution $\rho$ of (4.11), whose initial datum is $\delta_{x_0}$, and justifies the computation by approximating with smooth solutions of unit mass. The Lean states it for positive $C^{2,1}$ periodic classical solutions with $\int_Q m(\cdot, 0) = 1$; the passage to the Dirac datum is not formalized.
   - The book's constant "does not depend on the solution". The Lean's $C$ depends only on $\alpha$: it is chosen before $d$, $T$, $m$ and $b$.
   - The book uses Jensen's inequality for $\int\rho^\alpha \le 1$; the Lean uses the pointwise inequality $z^\alpha \le \alpha z + 1 - \alpha$, with the same consequence on a cell of unit measure.
   - The torus is modelled by periodic functions on $\mathbb{R}^d$; the gradient is Mathlib's `gradient`.
3. Vacuity check: $m > 0$ is $C^2$ in $x$, so $m^{\alpha/2}$ is differentiable and its gradient is genuine. The integrands are continuous on $\mathbb{R}^d \times [0, T]$, so the inner integrals are finite and continuous in $t$ and the time integrals are not junk values. The hypotheses are satisfiable ($m = 1$, $b = 0$, any $d$ and $T$), and the conclusion, with $C$ chosen before the solution, is a genuine uniform bound.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.IntegrabilityEstimates`

**Lean:** `PDEBase.FokkerPlanck.fokker_planck_power_gradient_bound`, in `PDEBase.FokkerPlanck.IntegrabilityEstimates`

```lean
PDEBase.FokkerPlanck.fokker_planck_power_gradient_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
  ∃ C,
    0 < C ∧
      ∀ {d : ℕ} {T : ℝ},
        0 < T →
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
                            ∫ (t : ℝ) in 0..T,
                                ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                  AnalysisBase.Domains.euclideanCell d,
                                  ‖gradient (fun y => m (y, t) ^ (α / 2)) x‖ ^ 2 ≤
                              C +
                                C *
                                  ∫ (t : ℝ) in 0..T,
                                    ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                      AnalysisBase.Domains.euclideanCell d,
                                      ‖b (x, t)‖ ^ 2 * m (x, t) ^ α
```

**Proof record:** [[Fokker-Planck-Power-Gradient-Bound.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
