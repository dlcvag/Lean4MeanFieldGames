---
type: "theorem"
title: "Logarithmic and inverse entropy dissipation inequalities for Fokker–Planck"
summary: "Universal differential inequalities for the integrals of 1/m, ln m, and m ln m along positive periodic classical solutions of the Fokker–Planck equation."
tags: ["pde", "fokker-planck", "entropy"]
aliases: []
lean: ["PDEBase.FokkerPlanck.fokker_planck_log_entropy_dissipation"]
challenge: "Challenges.PDEBase.FokkerPlanck.EntropyDissipation"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

There exist universal constants $C > 0$ and $c > 0$ such that for every $d \in \mathbb{N}$, every $T > 0$, and all functions $m : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ and $b : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$ that are continuously differentiable on $\mathbb{R}^d \times [0, T]$, satisfy that for every $t \in [0, T]$ the slice $x \mapsto m(x, t)$ is twice continuously differentiable on $\mathbb{R}^d$, $\mathbb{Z}^d$-periodic ([[Smooth-Periodic-Function]]), and strictly positive ($m(x, t) > 0$ for all $x \in \mathbb{R}^d$), satisfy that $x \mapsto b(x, t)$ is $\mathbb{Z}^d$-periodic ([[Smooth-Periodic-Function]]) for every $t \in [0, T]$, and solve the Fokker–Planck equation
$$
\partial_t m(x, t) + \sum_{i=1}^d \partial_{x_i}\bigl(b_i(x, t)\,m(x, t)\bigr) = \sum_{i=1}^d \partial_{x_i}^2 m(x, t)
$$
for every $x \in \mathbb{R}^d$ and $t \in [0, T]$ (where $\partial_t$ is the derivative within $[0, T]$ and $\partial_{x_i}$ is the $i$-th spatial coordinate partial derivative, [[Smooth-Periodic-Function]]), the three functionals over the half-open unit cell $(0, 1]^d$ ([[Torus-Measure]]),
$$
s \mapsto \int_{(0, 1]^d} \frac{1}{m(x, s)}\,dx, \qquad
s \mapsto \int_{(0, 1]^d} \ln m(x, s)\,dx, \qquad
s \mapsto \int_{(0, 1]^d} m(x, s)\ln m(x, s)\,dx,
$$
are continuously differentiable on $[0, T]$, and for every $t \in [0, T]$:
$$
\frac{d}{dt}\int_{(0, 1]^d} \frac{1}{m(x, t)}\,dx \le C \int_{(0, 1]^d} \frac{\lVert b(x, t) \rVert^2}{m(x, t)}\,dx - c \int_{(0, 1]^d} \frac{\lVert \nabla_x m(x, t) \rVert^2}{m(x, t)^3}\,dx,
$$
$$
-C \int_{(0, 1]^d} \lVert b(x, t) \rVert^2\,dx + c \int_{(0, 1]^d} \lVert \nabla_x \ln m(x, t) \rVert^2\,dx \le \frac{d}{dt}\int_{(0, 1]^d} \ln m(x, t)\,dx,
$$
$$
\frac{d}{dt}\int_{(0, 1]^d} m(x, t)\ln m(x, t)\,dx \le \int_{(0, 1]^d} \lVert b(x, t) \rVert\,\lVert \nabla_x m(x, t) \rVert\,dx - \int_{(0, 1]^d} \frac{\lVert \nabla_x m(x, t) \rVert^2}{m(x, t)}\,dx.
$$

## Why it matters

These three differential inequalities convert $L^2$ bounds on the drift $b$ into dissipation bounds on $\nabla_x m$ and $\nabla_x \ln m$. The logarithmic inequality directly yields the integrated $L^2$ estimate on $\nabla_x \ln m$ in [[Fokker-Planck-Grad-Log-L2-Bound]], and the $m \ln m$ and $1/m$ inequalities provide standard Shannon-entropy and lower-bound estimates for Fokker–Planck equations in mean-field games.

## Proof idea

Apply the second identity of [[Fokker-Planck-Entropy-Dissipation]] to $\phi(z) = 1/z$ ($\phi''(z) = 2/z^3$), $\phi(z) = \ln z$ ($\phi''(z) = -1/z^2$), and $\phi(z) = z \ln z$ ($\phi''(z) = 1/z$), all of which are $C^2$ on $(0, \infty)$. Estimate the drift inner product $\langle \nabla_x m, b \rangle$ by Cauchy–Schwarz and, for the first two inequalities, absorb half of the gradient term by completing the square (Young's inequality), which yields universal constants $C = 1$ and $c = 1/2$.

## Fidelity

This is Gomes, Pimentel, and Voskanyan (`GPV`, 2016), Chapter 4, §4.2, Proposition 4.5, inequalities (4.7), (4.8), and (4.9), printed pp. 36–37.

- **Ordering of (4.8):** Inequality (4.8) is stated in `≤` form rather than `≥` form, with the same mathematical content.
- **Universal constants:** Quantifying `∃ C > 0, ∃ c > 0` before $d$, $T$, $m$, and $b$ makes explicit that $C$ and $c$ are universal constants independent of dimension, horizon, and solution (witnessed by $C = 1$ and $c = 1/2$).
- **Typo in source prose:** The proof text on printed p. 36 of `GPV` misprints the first two test functions as $\phi(z) = 1/z^2$ and $\phi(z) = 1/z$; the displayed inequalities (4.7)–(4.8) correspond to $\phi(z) = 1/z$ and $\phi(z) = \ln z$, which are what Lean proves.
- **Regularity and torus model:** As in [[Fokker-Planck-Entropy-Dissipation]], smoothness on $\mathbb{T}^d \times [0, T]$ is formalized via `ContDiffOn ℝ 1`, spatial `ContDiff ℝ 2`, `AnalysisBase.Domains.IsPeriodic`, and integrals over `AnalysisBase.Domains.euclideanCell d`, with $d = 0$ allowed.
- **Vacuity check:** Strict positivity $m(x, t) > 0$ prevents division by $0$ in $1/m$, $\lVert \nabla_x m \rVert^2 / m^3$, and $\lVert \nabla_x m \rVert^2 / m$, and ensures $\ln(m(x, t))$ is evaluated strictly inside $(0, \infty)$ where $\ln$ is smooth so $\nabla_x \ln m$ is a genuine classical gradient. As in [[Fokker-Planck-Entropy-Dissipation]], $0 < T$ guarantees genuine `derivWithin` derivatives (and `ContDiffOn ℝ 1` is concluded for all three functionals), all spatial derivatives are genuine, all integrands are continuous on $\mathbb{R}^d$ and hence genuinely integrable on $(0, 1]^d$, and the hypotheses are satisfiable (e.g., $m \equiv 1$, $b \equiv 0$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.EntropyDissipation`

**Lean:** `PDEBase.FokkerPlanck.fokker_planck_log_entropy_dissipation`, in `PDEBase.FokkerPlanck.EntropyDissipation`

```lean
PDEBase.FokkerPlanck.fokker_planck_log_entropy_dissipation :
  ∃ C > 0,
    ∃ c > 0,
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
                          ContDiffOn ℝ 1
                              (fun s =>
                                ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                  AnalysisBase.Domains.euclideanCell d, 1 / m (x, s))
                              (Set.Icc 0 T) ∧
                            ContDiffOn ℝ 1
                                (fun s =>
                                  ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                    AnalysisBase.Domains.euclideanCell d, Real.log (m (x, s)))
                                (Set.Icc 0 T) ∧
                              ContDiffOn ℝ 1
                                  (fun s =>
                                    ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                      AnalysisBase.Domains.euclideanCell d,
                                      m (x, s) * Real.log (m (x, s)))
                                  (Set.Icc 0 T) ∧
                                ∀ t ∈ Set.Icc 0 T,
                                  derivWithin
                                        (fun s =>
                                          ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                            AnalysisBase.Domains.euclideanCell d, 1 / m (x, s))
                                        (Set.Icc 0 T) t ≤
                                      (C *
                                          ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                            AnalysisBase.Domains.euclideanCell d,
                                            ‖b (x, t)‖ ^ 2 / m (x, t)) -
                                        c *
                                          ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                            AnalysisBase.Domains.euclideanCell d,
                                            ‖gradient (fun y => m (y, t)) x‖ ^ 2 / m (x, t) ^ 3 ∧
                                    -(C *
                                              ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                                AnalysisBase.Domains.euclideanCell d,
                                                ‖b (x, t)‖ ^ 2) +
                                          c *
                                            ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                              AnalysisBase.Domains.euclideanCell d,
                                              ‖gradient (fun y => Real.log (m (y, t))) x‖ ^ 2 ≤
                                        derivWithin
                                          (fun s =>
                                            ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                              AnalysisBase.Domains.euclideanCell d,
                                              Real.log (m (x, s)))
                                          (Set.Icc 0 T) t ∧
                                      derivWithin
                                          (fun s =>
                                            ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                              AnalysisBase.Domains.euclideanCell d,
                                              m (x, s) * Real.log (m (x, s)))
                                          (Set.Icc 0 T) t ≤
                                        (∫ (x : EuclideanSpace ℝ (Fin d)) in
                                            AnalysisBase.Domains.euclideanCell d,
                                            ‖b (x, t)‖ * ‖gradient (fun y => m (y, t)) x‖) -
                                          ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                            AnalysisBase.Domains.euclideanCell d,
                                            ‖gradient (fun y => m (y, t)) x‖ ^ 2 / m (x, t)
```

**Proof record:** [[Fokker-Planck-Log-Entropy-Dissipation.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
