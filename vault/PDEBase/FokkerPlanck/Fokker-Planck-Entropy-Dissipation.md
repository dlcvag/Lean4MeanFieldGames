---
type: "theorem"
title: "Entropy dissipation identities for the Fokker–Planck equation"
summary: "Differentiating the integral of a C^2 function of a positive periodic classical Fokker–Planck solution gives two equivalent entropy dissipation identities."
tags: ["pde", "fokker-planck", "entropy"]
aliases: []
lean: ["PDEBase.FokkerPlanck.fokker_planck_entropy_dissipation"]
challenge: "Challenges.PDEBase.FokkerPlanck.EntropyDissipation"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and $T > 0$. Let $m : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ and $b : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$ be continuously differentiable on $\mathbb{R}^d \times [0, T]$. Suppose that for every $t \in [0, T]$, the function $x \mapsto m(x, t)$ is twice continuously differentiable on $\mathbb{R}^d$, $\mathbb{Z}^d$-periodic ([[Smooth-Periodic-Function]]), and strictly positive ($m(x, t) > 0$ for all $x \in \mathbb{R}^d$), and that $x \mapsto b(x, t)$ is $\mathbb{Z}^d$-periodic ([[Smooth-Periodic-Function]]).

Let $\phi : \mathbb{R} \to \mathbb{R}$ be twice continuously differentiable on $(0, \infty)$. Assume that $m$ satisfies the Fokker–Planck equation
$$
\partial_t m(x, t) + \sum_{i=1}^d \partial_{x_i}\bigl(b_i(x, t)\,m(x, t)\bigr) = \sum_{i=1}^d \partial_{x_i}^2 m(x, t)
$$
for every $x \in \mathbb{R}^d$ and $t \in [0, T]$, where $\partial_t$ denotes the derivative within $[0, T]$ and $\partial_{x_i}$ denotes the $i$-th spatial coordinate partial derivative ([[Smooth-Periodic-Function]]).

Then the entropy functional
$$
s \mapsto \int_{(0, 1]^d} \phi(m(x, s))\,dx
$$
over the half-open unit cell $(0, 1]^d$ ([[Torus-Measure]]) is continuously differentiable on $[0, T]$, and for every $t \in [0, T]$ both entropy dissipation identities hold:
$$
\frac{d}{dt}\int_{(0, 1]^d} \phi(m(x, t))\,dx + \int_{(0, 1]^d} \left(\sum_{i=1}^d \partial_{x_i} b_i(x, t)\right)\bigl(m(x, t)\phi'(m(x, t)) - \phi(m(x, t))\bigr)\,dx = -\int_{(0, 1]^d} \phi''(m(x, t))\,\lVert \nabla_x m(x, t) \rVert^2\,dx,
$$
$$
\frac{d}{dt}\int_{(0, 1]^d} \phi(m(x, t))\,dx - \int_{(0, 1]^d} m(x, t)\phi''(m(x, t))\,\langle \nabla_x m(x, t), b(x, t) \rangle\,dx = -\int_{(0, 1]^d} \phi''(m(x, t))\,\lVert \nabla_x m(x, t) \rVert^2\,dx.
$$

## Why it matters

These identities are the main engine for a priori energy and entropy estimates on periodic Fokker–Planck equations in mean-field games. Specializing $\phi$ to $z \mapsto z$ yields mass conservation, and specializing $\phi$ to $1/z$, $\ln z$, and $z \ln z$ yields the differential inequalities in [[Fokker-Planck-Log-Entropy-Dissipation]] and the integrated logarithmic gradient estimate in [[Fokker-Planck-Grad-Log-L2-Bound]].

## Proof idea

Differentiate $s \mapsto \int_{(0,1]^d} \phi(m(x, s))\,dx$ under the integral sign using the one-dimensional fundamental theorem of calculus on $[0, t]$, Fubini's theorem on $(0, 1]^d \times (0, t]$, and continuity of the time derivative to obtain both $C^1$ regularity on $[0, T]$ and the time-derivative formula $\int_{(0,1]^d} \phi'(m)\,\partial_t m\,dx$. Substitute the Fokker–Planck equation for $\partial_t m$ and integrate each coordinate term by parts over $(0, 1]^d$ using periodicity (via the box Gauss–Green identity, where opposite faces cancel): integrating $\phi'(m)\,\partial_{x_i}^2 m$ gives $-\phi''(m)(\partial_{x_i} m)^2$, integrating $\phi'(m)\,\partial_{x_i}(b_i m)$ gives $-m \phi''(m)(\partial_{x_i} m) b_i$, and integrating $\partial_{x_i}(b_i(m\phi'(m) - \phi(m)))$ converts the drift term between the two displayed forms.

## Fidelity

This is Gomes, Pimentel, and Voskanyan (`GPV`, 2016), Chapter 4, §4.2, Proposition 4.4, equations (4.5) and (4.6), printed p. 36.

- **Domain of $\phi$:** `GPV` writes $\phi \in C^2(\mathbb{R})$ while assuming $m > 0$. Lean weakens this to `ContDiffOn ℝ 2 φ (Set.Ioi 0)`, which strictly generalizes $\phi \in C^2(\mathbb{R})$ and allows direct specialization to $\phi(z) = 1/z$, $\ln z$, and $z \ln z$ in [[Fokker-Planck-Log-Entropy-Dissipation]] without cutoffs.
- **Regularity and torus model:** Smoothness on $\mathbb{T}^d \times [0, T]$ is formalized on $\mathbb{R}^d \times [0, T]$ as `ContDiffOn ℝ 1` in space-time for $m$ and $b$, `ContDiff ℝ 2` in space for $m(\cdot, t)$, and $\mathbb{Z}^d$-periodicity via `AnalysisBase.Domains.IsPeriodic`, with torus integrals taken over `AnalysisBase.Domains.euclideanCell d`. Dimension $d = 0$ is permitted and holds trivially.
- **Explicit $C^1$ conclusion:** Lean explicitly states `ContDiffOn ℝ 1` on $[0, T]$ for the entropy functional in addition to the pointwise `derivWithin` identities.
- **Vacuity check:** Because $0 < T$, $[0, T]$ has unique derivatives (`UniqueDiffOn ℝ (Set.Icc 0 T)`), so `derivWithin` is a genuine two-sided derivative on $(0, T)$ and one-sided derivative at $0, T$, never defaulting to $0$. Because $m(\cdot, t) \in C^2(\mathbb{R}^d)$ and $b(\cdot, t) \in C^1(\mathbb{R}^d)$, all `partialDeriv` and `gradient` evaluations are genuine classical derivatives. Because $m(x, t) > 0$ and $(0, \infty)$ is open, `deriv φ (m (x, t))` and `deriv (deriv φ) (m (x, t))` are genuine two-sided derivatives. Every integrand is continuous on $\mathbb{R}^d$ and integrated over the bounded set $(0, 1]^d$, so no Bochner integral defaults to $0$. The hypotheses are satisfiable (for example, $m \equiv 1$ and $b \equiv 0$ for any $d \in \mathbb{N}$, $T > 0$, and $\phi \in C^2((0, \infty))$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.EntropyDissipation`

**Lean:** `PDEBase.FokkerPlanck.fokker_planck_entropy_dissipation`, in `PDEBase.FokkerPlanck.EntropyDissipation`

```lean
PDEBase.FokkerPlanck.fokker_planck_entropy_dissipation {d : ℕ} {T : ℝ} (hT : 0 < T)
  {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
  {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)} {φ : ℝ → ℝ}
  (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
  (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 fun x => m (x, t))
  (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => m (x, t))
  (hm_pos : ∀ (x : EuclideanSpace ℝ (Fin d)), ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
  (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
  (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => b (x, t))
  (hφ : ContDiffOn ℝ 2 φ (Set.Ioi 0))
  (hpde :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Icc 0 T,
        derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
            ∑ i, AnalysisBase.Domains.partialDeriv i (fun y => (b (y, t)).ofLp i * m (y, t)) x =
          ∑ i,
            AnalysisBase.Domains.partialDeriv i
              (AnalysisBase.Domains.partialDeriv i fun y => m (y, t)) x) :
  ContDiffOn ℝ 1
      (fun s =>
        ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, φ (m (x, s)))
      (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T,
      derivWithin
              (fun s =>
                ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
                  φ (m (x, s)))
              (Set.Icc 0 T) t +
            ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
              (∑ i, AnalysisBase.Domains.partialDeriv i (fun y => (b (y, t)).ofLp i) x) *
                (m (x, t) * deriv φ (m (x, t)) - φ (m (x, t))) =
          -∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
              deriv (deriv φ) (m (x, t)) * ‖gradient (fun y => m (y, t)) x‖ ^ 2 ∧
        derivWithin
              (fun s =>
                ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
                  φ (m (x, s)))
              (Set.Icc 0 T) t -
            ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
              m (x, t) * deriv (deriv φ) (m (x, t)) *
                inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t)) =
          -∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
              deriv (deriv φ) (m (x, t)) * ‖gradient (fun y => m (y, t)) x‖ ^ 2
```

**Proof record:** [[Fokker-Planck-Entropy-Dissipation.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
