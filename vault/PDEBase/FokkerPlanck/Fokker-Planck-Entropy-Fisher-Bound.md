---
type: "theorem"
title: "Entropy and Fisher information bound for the Fokker–Planck equation"
summary: "For a positive periodic classical solution of m_t + div(b m) = Δm, the entropy ∫ m ln m at time T plus half the integrated Fisher information ∫∫ |Dm|²/(2m) is at most half of ∫∫ |b|² m plus the initial entropy (GPV Corollary 4.7)."
tags: ["pde", "fokker-planck", "entropy"]
aliases: []
lean: ["PDEBase.FokkerPlanck.fokker_planck_entropy_fisher_bound"]
challenge: "Challenges.PDEBase.FokkerPlanck.IntegrabilityEstimates"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ and $T > 0$. Let $m > 0$ and $b$ be as in [[Fokker-Planck-Entropy-Dissipation]]: $C^1$ on $\mathbb{R}^d \times [0, T]$, with $m(\cdot, t)$ of class $C^2$, $\mathbb{Z}^d$-periodic ([[Smooth-Periodic-Function]]) and positive and $b(\cdot, t)$ periodic for every $t \in [0, T]$, solving $\partial_t m + \operatorname{div}(b m) = \Delta m$ classically on $\mathbb{R}^d \times [0, T]$. Let $Q = (0, 1]^d$ ([[Torus-Measure]]). Then
$$
\int_Q m(x, T)\ln m(x, T)\,dx + \int_0^T\!\!\int_Q \frac{\|\nabla_x m(x, t)\|^2}{2\, m(x, t)}\,dx\,dt \le \frac12\int_0^T\!\!\int_Q \|b(x, t)\|^2 m(x, t)\,dx\,dt + \int_Q m(x, 0)\ln m(x, 0)\,dx.
$$

## Why it matters

The Fisher information $\int |Dm|^2/m = 4\int|D\sqrt m|^2$ controls $\sqrt m$ in $H^1$, so a bound on the kinetic energy $\int\int |b|^2 m$, which a mean-field game supplies, gives regularity of the density. It is the entropy counterpart of [[Fokker-Planck-Grad-Log-L2-Bound]].

## Proof idea

The entropy inequality [[Fokker-Planck-Log-Entropy-Dissipation]] for $\phi(z) = z\ln z$ gives $\frac{d}{dt}\int_Q m\ln m \le \int_Q \|b\|\,\|Dm\| - \int_Q \frac{\|Dm\|^2}{m}$. Young's inequality $\|b\|\,\|Dm\| \le \frac12\|b\|^2 m + \frac{\|Dm\|^2}{2m}$ leaves $\frac{d}{dt}\int_Q m\ln m + \int_Q\frac{\|Dm\|^2}{2m} \le \frac12\int_Q\|b\|^2 m$; integrate over $[0, T]$ by the fundamental theorem of calculus.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §4.2, Corollary 4.7, printed p. 37 (the displayed inequality after "Then,"; it is unnumbered, and the label (4.11) on that page belongs to the problem with a Dirac initial datum).
2. Differences from the source:
   - The book assumes $m$ smooth with $m(\cdot, 0) = m_0$, $\int m_0 = 1$ and $m_0 > 0$. The Lean asks $C^{2,1}$ regularity, periodicity and positivity on $[0, T]$; no normalization is assumed, since the proof does not use it, and positivity of $m_0$ is the case $t = 0$ of positivity of $m$.
   - The torus is modelled by periodic functions on $\mathbb{R}^d$ and integrals over the unit cell; the gradient is Mathlib's `gradient` of $x \mapsto m(x, t)$.
3. Vacuity check: $m(\cdot, t)$ is $C^2$ and positive, so the gradient and the quotient $\|\nabla m\|^2/(2m)$ are genuine (no division by $0$), and $\ln m$ is the logarithm of a positive number. The inner integrands are continuous on $\mathbb{R}^d \times [0, T]$, so the space integrals are finite and continuous in $t$ and the time integrals are of integrable functions; no junk value $0$ enters. The hypotheses are satisfiable ($m = 1$, $b = 0$: both sides are $0$; $m = 1 + \tfrac12 e^{-4\pi^2 t}\cos(2\pi x_1)$, $b = 0$ gives a strict inequality).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.IntegrabilityEstimates`

**Lean:** `PDEBase.FokkerPlanck.fokker_planck_entropy_fisher_bound`, in `PDEBase.FokkerPlanck.IntegrabilityEstimates`

```lean
PDEBase.FokkerPlanck.fokker_planck_entropy_fisher_bound {d : ℕ} {T : ℝ} (hT : 0 < T)
  {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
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
              (AnalysisBase.Domains.partialDeriv i fun y => m (y, t)) x) :
  (∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
        m (x, T) * Real.log (m (x, T))) +
      ∫ (t : ℝ) in 0..T,
        ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
          ‖gradient (fun y => m (y, t)) x‖ ^ 2 / (2 * m (x, t)) ≤
    (1 / 2 *
        ∫ (t : ℝ) in 0..T,
          ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
            ‖b (x, t)‖ ^ 2 * m (x, t)) +
      ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
        m (x, 0) * Real.log (m (x, 0))
```

**Proof record:** [[Fokker-Planck-Entropy-Fisher-Bound.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
