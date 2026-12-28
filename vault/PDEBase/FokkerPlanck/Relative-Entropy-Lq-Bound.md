---
type: "theorem"
title: "Integrability of a Fokker–Planck solution relative to another"
summary: "If m > 0 and ρ = θm (θ > 0) are periodic C2 solutions of the same Fokker–Planck equation, the initial relative entropy ∫ θ^p m is at most C₁ and ∫ m^r ≤ C₂ for all times, with p = q/a and r = (q - a)/(1 - a), then ∫ ρ^q ≤ C₁ + C₂ for all times (GPV Corollary 4.25)."
tags: ["pde", "fokker-planck", "lp-spaces"]
aliases: []
lean: ["PDEBase.FokkerPlanck.relativeEntropy_rho_lp_bound"]
challenge: "Challenges.PDEBase.FokkerPlanck.RelativeEntropyIntegral"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, $T > 0$, $0 < a < 1$, $q > 1$, $p = \frac qa$, $r = \frac{q - a}{1 - a}$, and $C_1, C_2 \in \mathbb{R}$. Let $m, \theta, b, \rho$ be as in [[Relative-Entropy-Power-Identity]] ($C^2$ resp. $C^1$, periodic, $m > 0$, $\theta > 0$, $\rho = \theta m$, and $m$, $\rho$ classical solutions of the same Fokker–Planck equation on $\mathbb{R}^d \times [0, T]$), and $Q = (0, 1]^d$ ([[Torus-Measure]]). If
$$
\int_Q \theta(x, 0)^p m(x, 0)\,dx \le C_1 \quad\text{and}\quad \int_Q m(x, t)^r\,dx \le C_2 \ \text{ for every } t \in [0, T],
$$
then $\int_Q \rho(x, t)^q\,dx \le C_1 + C_2$ for every $t \in [0, T]$.

Periodicity in $x$ is integer-lattice periodicity, and coordinate derivatives are classical ([[Smooth-Periodic-Function]]).

## Why it matters

In a mean-field game one often has $L^r$ bounds on the equilibrium density $m$; this corollary transfers them to any other solution $\rho$ of the same Fokker–Planck equation, for instance a perturbation or the solution of an adjoint problem, provided the initial relative entropy is finite.

## Proof idea

By [[Relative-Entropy-Interpolation]] at time $t$, $\int_Q\rho^q \le \int_Q\theta^p m + \int_Q m^r$. The first term is at most its initial value by [[Relative-Entropy-Power-Identity]] ($p = q/a > 1$), hence at most $C_1$, and the second is at most $C_2$.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §4.5, Corollary 4.25, printed p. 47.
2. Differences from the source: the book assumes $m \in L^\infty([0, T], L^r(\mathbb{T}^d))$ and concludes $\int\rho^q \le C$; the Lean takes the explicit bound $C_2$ on $\int_Q m^r$ and gets the explicit constant $C_1 + C_2$. The exponents are given through $a$ by (4.41)–(4.42). As in [[Relative-Entropy-Power-Identity]], the Lean assumes $\theta > 0$ and $C^2$ (resp. $C^1$) periodic data instead of smooth data on $\mathbb{T}^d$.
3. Vacuity check: all integrands are continuous on $\mathbb{R}^d$ at each fixed time and $Q$ is bounded, so no integral is a junk value. The hypotheses are satisfiable together (the example of [[Relative-Entropy-Power-Identity]] with $C_1 = \int_Q\theta(\cdot, 0)^p$ and $C_2 = 1$), and the conclusion is a genuine uniform bound.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.RelativeEntropyIntegral`

**Lean:** `PDEBase.FokkerPlanck.relativeEntropy_rho_lp_bound`, in `PDEBase.FokkerPlanck.RelativeEntropyIntegral`

```lean
PDEBase.FokkerPlanck.relativeEntropy_rho_lp_bound {d : ℕ} {T a q p r C₁ C₂ : ℝ} (hT : 0 < T)
  (ha0 : 0 < a) (ha1 : a < 1) (hq : 1 < q) (hp_eq : p = q / a) (hr_eq : r = (q - a) / (1 - a))
  {m ρ θ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
  {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
  (hm : ContDiffOn ℝ 2 m (Set.univ ×ˢ Set.Icc 0 T))
  (hθ : ContDiffOn ℝ 2 θ (Set.univ ×ˢ Set.Icc 0 T))
  (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
  (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => m (x, t))
  (hθ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => θ (x, t))
  (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => b (x, t))
  (hm_pos : ∀ (x : EuclideanSpace ℝ (Fin d)), ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
  (hθ_pos : ∀ (x : EuclideanSpace ℝ (Fin d)), ∀ t ∈ Set.Icc 0 T, 0 < θ (x, t))
  (hρ_eq : ∀ (x : EuclideanSpace ℝ (Fin d)), ∀ t ∈ Set.Icc 0 T, ρ (x, t) = θ (x, t) * m (x, t))
  (hm_pde :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Icc 0 T,
        derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
            ∑ i, AnalysisBase.Domains.partialDeriv i (fun y => (b (y, t)).ofLp i * m (y, t)) x =
          ∑ i,
            AnalysisBase.Domains.partialDeriv i
              (fun y => AnalysisBase.Domains.partialDeriv i (fun z => m (z, t)) y) x)
  (hρ_pde :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Icc 0 T,
        derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t +
            ∑ i, AnalysisBase.Domains.partialDeriv i (fun y => (b (y, t)).ofLp i * ρ (y, t)) x =
          ∑ i,
            AnalysisBase.Domains.partialDeriv i
              (fun y => AnalysisBase.Domains.partialDeriv i (fun z => ρ (z, t)) y) x)
  (hinit :
    ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
        θ (x, 0) ^ p * m (x, 0) ≤
      C₁)
  (hm_Lr :
    ∀ t ∈ Set.Icc 0 T,
      ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m (x, t) ^ r ≤ C₂)
  (t : ℝ) :
  t ∈ Set.Icc 0 T →
    ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, ρ (x, t) ^ q ≤ C₁ + C₂
```

**Proof record:** [[Relative-Entropy-Lq-Bound.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
