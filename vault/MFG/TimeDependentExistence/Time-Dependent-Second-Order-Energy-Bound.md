---
type: "theorem"
title: "Second-order energy estimate for a time-dependent mean-field game"
summary: "Testing the time-dependent mean-field game system with the spatial Laplacians of the value function and density bounds the weighted Hessian and coupling-gradient energy uniformly in viscosity and coupling."
tags: ["mfg", "time-dependent-existence", "a-priori-estimates", "second-order-energy"]
aliases: []
lean: ["MFG.TimeDependentExistence.timeDependent_second_order_energy_bound"]
challenge: "Challenges.MFG.TimeDependentExistence.SecondOrderEnergy"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \ge 0$ be an integer, let $T > 0$, and let $V, u_T, m_0$ be [[Smooth-Periodic-Function|smooth $\mathbb{Z}^d$-periodic functions]] on $\mathbb{R}^d$ with
$$
\int_{(0,1]^d} m_0(x) \, dx = 1,
$$
where $(0, 1]^d$ is the [[Torus-Measure|unit cell]] with Lebesgue measure and $\partial_i$ denotes the [[Smooth-Periodic-Function|coordinate partial derivative]].

Then there exists a constant $C > 0$ such that for every $\epsilon \in \mathbb{R}$, every function $F : \mathbb{R} \to \mathbb{R}$ that is $C^\infty$ on $(0, \infty)$, and all jointly $C^\infty$ functions $u, m : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ satisfying:
- $u(t, \cdot)$ and $m(t, \cdot)$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] and $m(t, x) > 0$ for all $t \in [0, T]$ and $x \in \mathbb{R}^d$;
- the Hamilton–Jacobi equation
$$
-\partial_t u(t, x) - \epsilon \sum_{i=1}^d \partial_i \bigl(\partial_i u(t, \cdot)\bigr)(x) + \frac{1}{2} \sum_{i=1}^d \bigl(\partial_i u(t, \cdot)(x)\bigr)^2 + V(x) = F\bigl(m(t, x)\bigr)
$$
and the Fokker–Planck equation
$$
\partial_t m(t, x) - \epsilon \sum_{i=1}^d \partial_i \bigl(\partial_i m(t, \cdot)\bigr)(x) - \sum_{i=1}^d \partial_i \bigl(m(t, \cdot) \cdot \partial_i u(t, \cdot)\bigr)(x) = 0
$$
hold for all $t \in [0, T]$ and $x \in \mathbb{R}^d$;
- $u(T, x) = u_T(x)$ and $m(0, x) = m_0(x)$ for all $x \in \mathbb{R}^d$;

the second-order space-time energy satisfies
$$
\int_0^T \int_{(0,1]^d} \left( \left( \sum_{i=1}^d \sum_{j=1}^d \bigl(\partial_i (\partial_j u(t, \cdot))(x)\bigr)^2 \right) m(t, x) + F'\bigl(m(t, x)\bigr) \sum_{i=1}^d \bigl(\partial_i m(t, \cdot)(x)\bigr)^2 \right) dx \, dt \le C + C \int_{(0,1]^d} \lvert u(0, x) \rvert \, dx.
$$

## Why it matters

This is the fundamental second-order energy estimate for time-dependent quadratic-Hamiltonian mean-field games on the torus. Because the constant $C > 0$ is independent of the viscosity $\epsilon$, the coupling $F$, and the solution $(u, m)$, it supplies uniform $L^2$ control of $\sqrt{m}\,D^2 u$ and $\sqrt{F'(m)}\,Dm$ (when $F' \ge 0$) in terms of $\int \lvert u(0, x) \rvert\,dx$, which is the key step toward higher regularity and vanishing-viscosity compactness.

## Proof idea

Differentiate the Hamilton–Jacobi equation in space and test with $\Delta m$ (equivalently, integrate $\Delta u \cdot \partial_t m + \Delta m \cdot \partial_t u$ against the two equations over $[0, T] \times (0, 1]^d$). Integrating the time derivative $\frac{d}{dt} \int_{(0,1]^d} u \Delta m \, dx$ from $0$ to $T$ produces the boundary terms $\int_{(0,1]^d} m(T, x) \Delta u_T(x) \, dx - \int_{(0,1]^d} u(0, x) \Delta m_0(x) \, dx$. Periodic integration by parts cancels the fourth-order viscosity terms $\epsilon \int \Delta u \Delta m$ against each other, transforms the transport and quadratic-Hamiltonian terms via the Bochner-type identity into $\int \lvert D^2 u \rvert^2 m \, dx$, and converts $\int F(m) \Delta m \, dx$ into $-\int F'(m) \lvert Dm \rvert^2 \, dx$. The remaining potential term $\int V \Delta m \, dx = \int m \Delta V \, dx$ and the terminal term $\int m(T) \Delta u_T \, dx$ are bounded using mass conservation $\int_{(0,1]^d} m(t, x) \, dx = 1$ and the suprema of $\lvert \Delta V \rvert$, $\lvert \Delta u_T \rvert$, and $\lvert \Delta m_0 \rvert$.

## Fidelity

This is Gomes, Pimentel, and Voskanyan (`GPV`, 2016), Section 6.4, Proposition 6.10, printed p. 65, for classical solutions of `(6.2)`–`(6.3)` on printed p. 61.

Differences from the source:
- Functions on $\mathbb{T}^d$ are represented as smooth $\mathbb{Z}^d$-periodic lifts (`SmoothPeriodic d`) and spatially periodic functions on Euclidean $\mathbb{R}^d$, with spatial integrals over `euclideanCell d` with Lebesgue measure.
- The space-time integral is written with time on the outside (`∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, ...`), which equals the space-outer integral in `GPV` by joint continuity and Fubini's theorem.
- The existential constant $C > 0$ is quantified before `ε`, `F`, `u`, `m`, making explicit that $C$ depends only on $(d, T, V, u_T, m_0)$ and not on the viscosity, coupling, or solution.
- Neither $\epsilon \ge 0$ nor $F' \ge 0$ is needed for the algebraic identity and upper bound, so both sign assumptions are omitted; $F$ is assumed $C^\infty$ on $(0, \infty)$ (`ContDiffOn ℝ ∞ F (Ioi 0)`), matching `GPV` p. 61.
- The dimension $d \ge 0$ includes $d = 0$.

Vacuity checks:
- Joint smoothness of $u$ and $m$, positivity $m > 0$ on $[0, T] \times \mathbb{R}^d$, and `ContDiffOn ℝ ∞ F (Ioi 0)` guarantee that all time derivatives `deriv`, spatial `partialDeriv` expressions, and `deriv F (m t x)` are genuine classical derivatives everywhere on $[0, T] \times \mathbb{R}^d$.
- Because the integrand is jointly continuous on $[0, T] \times \mathbb{R}^d$, all inner cell integrals and the outer interval integral are genuine Bochner integrals and cannot default to $0$ from non-integrability.
- The hypotheses are satisfiable for every $d \ge 0$, $T > 0$, and $\epsilon \in \mathbb{R}$ (for example, $V = 0$, $u_T = 0$, $m_0 = 1$, $F = 0$, $u = 0$, $m = 1$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.TimeDependentExistence.SecondOrderEnergy`

**Lean:** `MFG.TimeDependentExistence.timeDependent_second_order_energy_bound`, in `MFG.TimeDependentExistence.SecondOrderEnergy`

```lean
MFG.TimeDependentExistence.timeDependent_second_order_energy_bound {d : ℕ} {T : ℝ} (hT : 0 < T)
  (V uT m0 : AnalysisBase.Domains.SmoothPeriodic d)
  (hm0_mass :
    ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m0.toFun x = 1) :
  ∃ C > 0,
    ∀ (ε : ℝ) (F : ℝ → ℝ) (u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiffOn ℝ (↑⊤) F (Set.Ioi 0) →
        ContDiff ℝ (↑⊤) (Function.uncurry u) →
          ContDiff ℝ (↑⊤) (Function.uncurry m) →
            (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (u t)) →
              (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (m t)) →
                (∀ t ∈ Set.Icc 0 T, ∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m t x) →
                  (∀ t ∈ Set.Icc 0 T,
                      ∀ (x : EuclideanSpace ℝ (Fin d)),
                        -deriv (fun s => u s x) t -
                                ε *
                                  ∑ i,
                                    AnalysisBase.Domains.partialDeriv i
                                      (AnalysisBase.Domains.partialDeriv i (u t)) x +
                              (∑ i, AnalysisBase.Domains.partialDeriv i (u t) x ^ 2) / 2 +
                            V.toFun x =
                          F (m t x)) →
                    (∀ t ∈ Set.Icc 0 T,
                        ∀ (x : EuclideanSpace ℝ (Fin d)),
                          deriv (fun s => m s x) t -
                                ε *
                                  ∑ i,
                                    AnalysisBase.Domains.partialDeriv i
                                      (AnalysisBase.Domains.partialDeriv i (m t)) x -
                              ∑ i,
                                AnalysisBase.Domains.partialDeriv i
                                  (fun y => m t y * AnalysisBase.Domains.partialDeriv i (u t) y) x =
                            0) →
                      (∀ (x : EuclideanSpace ℝ (Fin d)), u T x = uT.toFun x) →
                        (∀ (x : EuclideanSpace ℝ (Fin d)), m 0 x = m0.toFun x) →
                          ∫ (t : ℝ) in 0..T,
                              ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                AnalysisBase.Domains.euclideanCell d,
                                (∑ i,
                                      ∑ j,
                                        AnalysisBase.Domains.partialDeriv i
                                            (AnalysisBase.Domains.partialDeriv j (u t)) x ^
                                          2) *
                                    m t x +
                                  deriv F (m t x) *
                                    ∑ i, AnalysisBase.Domains.partialDeriv i (m t) x ^ 2 ≤
                            C +
                              C *
                                ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                  AnalysisBase.Domains.euclideanCell d, |u 0 x|
```

**Proof record:** [[Time-Dependent-Second-Order-Energy-Bound.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
