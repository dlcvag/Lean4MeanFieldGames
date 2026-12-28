---
type: "theorem"
title: "First-order energy estimate for a time-dependent mean-field game"
summary: "Testing the time-dependent mean-field game system with Lasry–Lions multipliers bounds the space-time weighted Dirichlet energy and coupling integral uniformly in the solution."
tags: ["mfg", "time-dependent-existence", "a-priori-estimates", "energy-estimate"]
aliases: []
lean: ["MFG.TimeDependentExistence.timeDependent_first_order_energy_bound"]
challenge: "Challenges.MFG.TimeDependentExistence.FirstOrderEnergy"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \ge 0$ be an integer, let $\epsilon \ge 0$, $T > 0$, and $C_F \in \mathbb{R}$, and let $V, u_T, m_0$ be [[Smooth-Periodic-Function|smooth $\mathbb{Z}^d$-periodic functions]] on $\mathbb{R}^d$. Write $\partial_i$ for the [[Smooth-Periodic-Function|coordinate partial derivative]] and $(0, 1]^d$ for the [[Torus-Measure|unit cell]] with Lebesgue measure. Assume that $m_0(x) > 0$ for all $x \in \mathbb{R}^d$, that
$$
\int_{(0,1]^d} m_0(x) \, dx = 1,
$$
and that $F : \mathbb{R} \to \mathbb{R}$ is continuous on $(0, \infty)$ and satisfies
$$
\int_{(0,1]^d} F\bigl(\rho(x)\bigr) \, dx \le C_F + \frac{1}{2} \int_{(0,1]^d} \rho(x) F\bigl(\rho(x)\bigr) \, dx
$$
for every [[Smooth-Periodic-Function|smooth $\mathbb{Z}^d$-periodic function]] $\rho$ with $\rho(x) > 0$ for all $x \in \mathbb{R}^d$ and $\int_{(0,1]^d} \rho(x) \, dx = 1$.

Then there exists a constant $C > 0$ such that for all jointly $C^\infty$ functions $u, m : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ satisfying:
- $u(t, \cdot)$ and $m(t, \cdot)$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] and $m(t, x) > 0$ for all $t \in [0, T]$ and $x \in \mathbb{R}^d$;
- $u(T, x) = u_T(x)$ and $m(0, x) = m_0(x)$ for all $x \in \mathbb{R}^d$;
- the Hamilton–Jacobi equation
$$
-\partial_t u(t, x) - \epsilon \sum_{i=1}^d \partial_i \bigl(\partial_i u(t, \cdot)\bigr)(x) + \frac{1}{2} \sum_{i=1}^d \bigl(\partial_i u(t, \cdot)(x)\bigr)^2 + V(x) = F\bigl(m(t, x)\bigr)
$$
and the Fokker–Planck equation
$$
\partial_t m(t, x) - \epsilon \sum_{i=1}^d \partial_i \bigl(\partial_i m(t, \cdot)\bigr)(x) - \sum_{i=1}^d \partial_i \bigl(m(t, \cdot) \cdot \partial_i u(t, \cdot)\bigr)(x) = 0
$$
hold for all $t \in [0, T]$ and $x \in \mathbb{R}^d$;

the space-time energy satisfies
$$
\int_0^T \int_{(0,1]^d} \left( \bigl(m(t, x) + m_0(x)\bigr) \frac{1}{2} \sum_{i=1}^d \bigl(\partial_i u(t, \cdot)(x)\bigr)^2 + m(t, x) F\bigl(m(t, x)\bigr) \right) dx \, dt \le C.
$$

## Why it matters

This is the time-dependent counterpart of [[Stationary-MFG-First-Order-Energy-Bound]], giving a uniform a priori bound on $\int_0^T \int_{\mathbb{T}^d} (m + m_0) \lvert Du \rvert^2 / 2 + m F(m)$ in terms of the problem data alone. It is the starting point for higher-order regularity and existence arguments for time-dependent mean-field games.

## Proof idea

Multiply the Hamilton–Jacobi equation by $m - m_0$ and the Fokker–Planck equation by $u - u_T$, subtract the two identities, and integrate over $[0, T] \times (0, 1]^d$. Integrating the time-derivative combination $\partial_t\bigl((u - u_T)(m - m_0)\bigr)$ over $[0, T]$ vanishes because $u(T, \cdot) = u_T$ and $m(0, \cdot) = m_0$. Spatial periodic integration by parts cancels the cross-Laplacian terms $-\epsilon \Delta u \cdot m$ and $\epsilon \Delta m \cdot u$, converts $-\operatorname{div}(m Du) u$ into $m \lvert Du \rvert^2$, and yields an identity with $\int_0^T \int_{(0,1]^d} ((m + m_0) \lvert Du \rvert^2 / 2 + m F(m))$ on the left.

The remaining boundary and viscosity terms are bounded using mass conservation $\int_{(0,1]^d} m(t, x)\,dx = 1$, Young's inequality on $\epsilon \int Du \cdot D m_0$ (producing the Fisher information $\epsilon^2 \int \lvert Dm_0 \rvert^2 / m_0$ while absorbing $\frac{1}{4} m_0 \lvert Du \rvert^2$), Young's inequality on $\int m Du \cdot Du_T$ (absorbing $\frac{1}{4} m \lvert Du \rvert^2$), and the suprema of $\lvert V \rvert$, $\lvert \Delta u_T \rvert$, and $\lvert Du_T \rvert^2$. Finally, the universal coupling hypothesis on smooth positive unit-mass densities together with continuity of $F$ on $(0, \infty)$ and $0 < \min m_0 \le m_0 \le \max m_0$ gives a uniform constant $C_0$ (independent of $m$) such that $\int m_0 F(m) \le C_0 + \frac{1}{2} \int m F(m)$, absorbing the coupling term into the left-hand side.

## Fidelity

This is Gomes, Pimentel, and Voskanyan (`GPV`, 2016), Section 6.2, Proposition 6.6, printed p. 63.

Differences from the source:
- Functions on $\mathbb{T}^d$ are represented as smooth $\mathbb{Z}^d$-periodic lifts (`SmoothPeriodic d`) and spatially periodic functions on Euclidean $\mathbb{R}^d$, with spatial integrals over `euclideanCell d` with Lebesgue measure.
- The space-time integral is written with time on the outside (`∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, ...`), which equals the space-outer integral in `GPV` by joint continuity and Fubini's theorem.
- Smoothness of $F$ on $(0, \infty)$ is relaxed to continuity (`ContinuousOn F (Set.Ioi 0)`), with $F$ totalized as `F : ℝ → ℝ`.
- Condition `(6.4)` of `GPV` (p. 61) is stated universally over all positive unit-mass `ρ : SmoothPeriodic d`, which is needed to obtain a uniform weighted bound $\int m_0 F(m) \le C_0 + \frac{1}{2} \int m F(m)$ independent of $m$ when $\max m_0 > 2$.
- The existential constant $C > 0$ is quantified before $(u, m)$, matching the source's uniformity claim, and $d \ge 0$ includes $d = 0$.

Vacuity checks:
- Because $u$ and $m$ are jointly $C^\infty$ on $\mathbb{R} \times \mathbb{R}^d$, every time derivative `deriv` and spatial `partialDeriv` in the equations and conclusion is a genuine classical derivative.
- Because $u, m$ are jointly $C^\infty$, $m > 0$ on $[0, T] \times \mathbb{R}^d$, and `ContinuousOn F (Set.Ioi 0)` holds, the integrand is jointly continuous on $[0, T] \times \mathbb{R}^d$, so both the inner cell integral and outer interval integral are genuine Bochner integrals and cannot default to $0$ from non-integrability.
- The hypotheses are satisfiable for every $d \ge 0$, $\epsilon \ge 0$, $T > 0$, and $C_F \ge 0$ (for example, $V = 0$, $u_T = 0$, $m_0 = 1$, $F = 0$, $u = 0$, $m = 1$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.TimeDependentExistence.FirstOrderEnergy`

**Lean:** `MFG.TimeDependentExistence.timeDependent_first_order_energy_bound`, in `MFG.TimeDependentExistence.FirstOrderEnergy`

```lean
MFG.TimeDependentExistence.timeDependent_first_order_energy_bound {d : ℕ}
  (V uT m0 : AnalysisBase.Domains.SmoothPeriodic d) (F : ℝ → ℝ) (CF ε T : ℝ) (hε : 0 ≤ ε)
  (hT : 0 < T) (hm0_pos : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m0.toFun x)
  (hm0_mass :
    ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m0.toFun x = 1)
  (hF_cont : ContinuousOn F (Set.Ioi 0))
  (hF_cond :
    ∀ (ρ : AnalysisBase.Domains.SmoothPeriodic d),
      (∀ (x : EuclideanSpace ℝ (Fin d)), 0 < ρ.toFun x) →
        ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, ρ.toFun x = 1 →
          ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, F (ρ.toFun x) ≤
            CF +
              1 / 2 *
                ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
                  ρ.toFun x * F (ρ.toFun x)) :
  ∃ C > 0,
    ∀ (u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ (↑⊤) (Function.uncurry u) →
        ContDiff ℝ (↑⊤) (Function.uncurry m) →
          (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (u t)) →
            (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (m t)) →
              (∀ t ∈ Set.Icc 0 T, ∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m t x) →
                (∀ (x : EuclideanSpace ℝ (Fin d)), u T x = uT.toFun x) →
                  (∀ (x : EuclideanSpace ℝ (Fin d)), m 0 x = m0.toFun x) →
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
                                    (fun y => m t y * AnalysisBase.Domains.partialDeriv i (u t) y)
                                    x =
                              0) →
                        ∫ (t : ℝ) in 0..T,
                            ∫ (x : EuclideanSpace ℝ (Fin d)) in
                              AnalysisBase.Domains.euclideanCell d,
                              (m t x + m0.toFun x) *
                                  ((∑ i, AnalysisBase.Domains.partialDeriv i (u t) x ^ 2) / 2) +
                                m t x * F (m t x) ≤
                          C
```

**Proof record:** [[Time-Dependent-First-Order-Energy-Bound.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
