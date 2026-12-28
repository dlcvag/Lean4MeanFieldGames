---
type: "theorem"
title: "Conservation of Hamiltonian energy for potential mean-field games"
summary: "Along any smooth spatially periodic solution of a potential mean-field game system, the total Hamiltonian energy has time derivative zero at every instant."
tags: ["mfg", "potential-mfg", "energy-conservation", "hamiltonian"]
aliases: []
lean: ["MFG.Potential.hamiltonian_energy_conservation"]
challenge: "Challenges.MFG.Potential.EnergyConservation"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \ge 0$ be an integer and let $T, \epsilon \in \mathbb{R}$. Let $H : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$ be jointly $C^\infty$ and $\mathbb{Z}^d$-periodic in its first variable, meaning $H(x + k, p) = H(x, p)$ for all $k \in \mathbb{Z}^d$ and $x, p \in \mathbb{R}^d$. Let $\Phi : \mathbb{R} \to \mathbb{R}$ be $C^\infty$, and let $u, m : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ be jointly $C^\infty$ functions such that $u(t, \cdot)$ and $m(t, \cdot)$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] for all $t \in [0, T]$. Write $\partial_i$ for the [[Smooth-Periodic-Function|coordinate partial derivative]], $Du(t, x) = (\partial_1 u(t, \cdot)(x), \dots, \partial_d u(t, \cdot)(x))$, $\partial_{p_i} H(x, p) = \partial_i (H(x, \cdot))(p)$, and $(0, 1]^d$ for the [[Torus-Measure|unit cell]] with Lebesgue measure.

Assume that $(u, m)$ satisfies the potential mean-field game system
$$
-\partial_t u(t, x) + H\bigl(x, Du(t, x)\bigr) = \epsilon \sum_{i=1}^d \partial_i \bigl(\partial_i u(t, \cdot)\bigr)(x) + \Phi'\bigl(m(t, x)\bigr)
$$
and
$$
\partial_t m(t, x) - \sum_{i=1}^d \partial_i \Bigl( y \mapsto \partial_{p_i} H\bigl(y, Du(t, y)\bigr) \, m(t, y) \Bigr)(x) = \epsilon \sum_{i=1}^d \partial_i \bigl(\partial_i m(t, \cdot)\bigr)(x)
$$
for all $t \in [0, T]$ and $x \in \mathbb{R}^d$. Then for every $t \in [0, T]$, the Hamiltonian energy functional
$$
s \longmapsto \int_{(0,1]^d} \left( H\bigl(x, Du(s, x)\bigr) \, m(s, x) - \Phi\bigl(m(s, x)\bigr) + \epsilon \sum_{i=1}^d \partial_i u(s, \cdot)(x) \, \partial_i m(s, \cdot)(x) \right) dx
$$
is differentiable at $t$ with derivative $0$.

## Why it matters

Time-dependent potential mean-field games have a Hamiltonian (symplectic) structure in which the spatial energy $\int_{\mathbb{T}^d} (H(x, Du)\,m - \Phi(m) + \epsilon\,Du \cdot Dm)\,dx$ is conserved along classical trajectories. This conservation law links the kinetic energy $H(x, Du)\,m$ and the potential energy $\Phi(m)$ across time and is a key structural tool in a priori estimates and long-time behavior.

## Proof idea

Differentiate under the integral sign on the bounded unit cell $(0, 1]^d$ using joint smoothness of $H$, $\Phi$, $u$, and $m$ to obtain
$$
\frac{d}{dt} \int_{(0,1]^d} \bigl(H(x, Du)\,m - \Phi(m) + \epsilon\,Du \cdot Dm\bigr)\,dx
= \int_{(0,1]^d} \Bigl( \bigl(H(x, Du) - \Phi'(m)\bigr) \partial_t m + D_p H(x, Du) \cdot D(\partial_t u)\,m + \epsilon\,D(\partial_t u) \cdot Dm + \epsilon\,Du \cdot D(\partial_t m) \Bigr) dx.
$$
Integrate by parts in space on the periodic cell $(0, 1]^d$ to move spatial derivatives off $\partial_t u$ and $\partial_t m$:
$$
\int_{(0,1]^d} \Bigl( \bigl(H(x, Du) - \epsilon \Delta u - \Phi'(m)\bigr) \partial_t m - \bigl(\operatorname{div}(D_p H(x, Du)\,m) + \epsilon \Delta m\bigr) \partial_t u \Bigr) dx.
$$
Substituting the Hamilton–Jacobi equation $H(x, Du) - \epsilon \Delta u - \Phi'(m) = \partial_t u$ and the Fokker–Planck equation $\operatorname{div}(D_p H(x, Du)\,m) + \epsilon \Delta m = \partial_t m$ reduces the integrand to $\partial_t u \cdot \partial_t m - \partial_t m \cdot \partial_t u = 0$.

## Fidelity

This is Gomes, Pimentel, and Voskanyan (`GPV`, 2016), Section 6.7, Proposition 6.14, printed p. 67, for system `(6.15)`.

Differences from the source:
- Functions on $\mathbb{T}^d$ are represented as spatially $\mathbb{Z}^d$-periodic lifts on Euclidean $\mathbb{R}^d$, with spatial integrals over `euclideanCell d` with Lebesgue measure.
- The conclusion is stated as `HasDerivAt (...) 0 t` rather than bare `deriv (...) t = 0`, which certifies differentiability of the spatial energy integral in time and prevents vacuity at non-differentiable points.
- Neither monotonicity of $\Phi$, positivity of $m$, nor $\epsilon \ge 0$ is used in the conservation calculation, so those sign assumptions are omitted; $\Phi$ is assumed globally $C^\infty$ on $\mathbb{R}$.
- The dimension $d \ge 0$ includes $d = 0$, and $T \in \mathbb{R}$ is unconstrained (when $T < 0$, the interval $[0, T]$ is empty).

Vacuity checks:
- Joint smoothness of $H$, $\Phi$, $u$, and $m$ guarantees that all time derivatives `deriv`, spatial and momentum `partialDeriv` expressions, and `deriv Φ (m t x)` are genuine classical derivatives everywhere.
- Continuity of the integrand on $\mathbb{R} \times \mathbb{R}^d$ guarantees that the Bochner integral over the bounded set `euclideanCell d` is genuine for every $s \in \mathbb{R}$, and `HasDerivAt` directly certifies differentiability at $t$.
- The hypotheses are satisfiable for every $d \ge 0$, $T \ge 0$, and $\epsilon \in \mathbb{R}$ (for example, $H = 0$, $\Phi = 0$, $u = 0$, $m = 0$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Potential.EnergyConservation`

**Lean:** `MFG.Potential.hamiltonian_energy_conservation`, in `MFG.Potential.EnergyConservation`

```lean
MFG.Potential.hamiltonian_energy_conservation {d : ℕ} (T ε : ℝ)
  (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (Φ : ℝ → ℝ)
  (u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (hH_smooth : ContDiff ℝ (↑⊤) (Function.uncurry H))
  (hH_per :
    ∀ (k : Fin d → ℤ) (x p : EuclideanSpace ℝ (Fin d)),
      H (x + WithLp.toLp 2 fun i => ↑(k i)) p = H x p)
  (hΦ_smooth : ContDiff ℝ (↑⊤) Φ) (hu_smooth : ContDiff ℝ (↑⊤) (Function.uncurry u))
  (hm_smooth : ContDiff ℝ (↑⊤) (Function.uncurry m))
  (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (u t))
  (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (m t))
  (hhj :
    ∀ t ∈ Set.Icc 0 T,
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        -deriv (fun s => u s x) t +
            H x (WithLp.toLp 2 fun i => AnalysisBase.Domains.partialDeriv i (u t) x) =
          ε *
              ∑ i,
                AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i (u t)) x +
            deriv Φ (m t x))
  (hfp :
    ∀ t ∈ Set.Icc 0 T,
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        deriv (fun s => m s x) t -
            ∑ i,
              AnalysisBase.Domains.partialDeriv i
                (fun y =>
                  AnalysisBase.Domains.partialDeriv i (H y)
                      (WithLp.toLp 2 fun j => AnalysisBase.Domains.partialDeriv j (u t) y) *
                    m t y)
                x =
          ε *
            ∑ i, AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i (m t)) x)
  (t : ℝ) :
  t ∈ Set.Icc 0 T →
    HasDerivAt
      (fun s =>
        ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
          H x (WithLp.toLp 2 fun i => AnalysisBase.Domains.partialDeriv i (u s) x) * m s x -
              Φ (m s x) +
            ε *
              ∑ i,
                AnalysisBase.Domains.partialDeriv i (u s) x *
                  AnalysisBase.Domains.partialDeriv i (m s) x)
      0 t
```

**Proof record:** [[Hamiltonian-Energy-Conservation.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
