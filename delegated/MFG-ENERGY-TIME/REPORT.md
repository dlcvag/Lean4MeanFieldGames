# MFG-ENERGY-TIME Report

## Summary

Stated and proved both time-dependent classical MFG estimates from Gomes, Pimentel and Voskanyan,
*Regularity Theory for Mean-Field Game Systems* (`GPV`, 2016; PDF page offset `0`), in
`lean/MFG/TimeDependentExistence/FirstOrderEnergy.lean` (`namespace MFG.TimeDependentExistence`),
matching the signatures recorded in `docs/proposals/MFG-ENERGY-TIME.md`:

1. **`MFG.TimeDependentExistence.valueFunction_lower_bound`** (`GPV`, Proposition 6.2, p. 62):
   Under $F \ge 0$ on $(0, \infty)$, $\epsilon \ge 0$, smooth $\mathbb{Z}^d$-periodic data
   $V, u_T \in C^\infty(\mathbb{T}^d)$, and a jointly smooth spatially periodic solution $u$ of the
   Hamilton–Jacobi equation in `(6.2)` with $u(T, \cdot) = u_T$ and $m > 0$ on $[0, T] \times
   \mathbb{R}^d$, every $(t, x) \in [0, T] \times \mathbb{R}^d$ satisfies
   $$
   u(t, x) \ge -\sup_{y \in \mathbb{R}^d} |u_T(y)| - (T - t) \sup_{y \in \mathbb{R}^d} |V(y)|.
   $$
   Proved directly on $[0, T] \times \mathbb{R}^d$ (covering $t = 0$, $t = T$, $\epsilon = 0$, and
   $d = 0$) by minimizing the backward perturbation
   $w(s, y) = u(s, y) + \|u_T\|_{L^\infty} + (T - s)\|V\|_{L^\infty} + \delta (T - s)$ on the
   compact cube $[0, T] \times [0, 1]^d$ and extending the minimum globally by spatial
   $\mathbb{Z}^d$-periodicity. Only the Hamilton–Jacobi equation, terminal condition, and
   positivity $m > 0$ enter the proof, so the Fokker–Planck equation is omitted from the theorem's
   hypotheses to avoid unused-variable warnings while applying directly to every classical solution
   of `(6.2)`–`(6.3)`.

2. **`MFG.TimeDependentExistence.timeDependent_first_order_energy_bound`** (`GPV`, Proposition 6.6,
   p. 63):
   For smooth periodic data $V, u_T, m_0 \in C^\infty(\mathbb{T}^d)$ with $m_0 > 0$ and
   $\int_{(0, 1]^d} m_0 = 1$, $\epsilon \ge 0$, $T > 0$, and a continuous coupling
   $F : (0, \infty) \to \mathbb{R}$ satisfying condition `(6.4)` from `GPV` (p. 61) across smooth
   positive unit-mass periodic densities, there exists $C > 0$ depending only on
   $(V, u_T, m_0, F, C_F, \epsilon, T)$ such that every classical solution $(u, m)$ of
   `(6.2)`–`(6.3)` satisfies
   $$
   \int_0^T \int_{(0, 1]^d} \left((m(t, x) + m_0(x)) \frac{|D_x u(t, x)|^2}{2}
     + m(t, x) F(m(t, x))\right) dx\,dt \le C.
   $$
   The existential constant $C > 0$ is quantified before $(u, m)$ so it depends only on the problem
   data.

## What Mathlib and `lean/` already had

- Searched `.lake/packages/mathlib` and `lean/` before stating either theorem; neither Proposition
  6.2 nor Proposition 6.6 was present. (Note: `lean/PDEBase/Parabolic/WeakMaximumPrinciple.lean`
  provides linear parabolic comparison on open spatial sets, whereas Proposition 6.2 is on the
  compact periodic torus with quadratic gradient term $|Du|^2 / 2 \ge 0$.)
- Reused the hybrid torus model from `AnalysisBase.Domains.TorusModel`:
  `SmoothPeriodic`, `IsPeriodic`, `euclideanCell`, `partialDeriv`, `integrableOn_euclideanCell`,
  `integral_partialDeriv_eq_zero`, and `periodic_cell_integration_by_parts`, together with Mathlib's
  `MeasureTheory.integral_prod`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`,
  `AddCircle.liftIoc`, and `Real.smoothTransition`.

## What was left out

Nothing was left out; both results compile without `sorry`, custom axioms, or metaprogramming.

## New public definitions

None. No `structure` for classical solutions and no public definitions were added; all helper
definitions and lemmas in `FirstOrderEnergy.lean` are marked `private`.

## Mathematical fidelity & notes for review

- **Condition `(6.4)` and the weighted term $\int m_0 F(m)$:** On p. 64 of `GPV`, testing `(6.2)`
  against $(m - m_0)$ and $(u - u_T)$ produces $\int_{\mathbb{T}^d} m_0 F(m)$ on the right-hand
  side, which the last line bounds via `(6.4)` ($\int F(\rho) \le C_F + \frac{1}{2}\int \rho
  F(\rho)$). If `(6.4)` were assumed *only* at the single density $m(t, \cdot)$, $\int m_0 F(m)$
  could not be bounded in terms of $C_F$ alone when $\max m_0 > 2$ (for example, if $F > 0$ near a
  concentration of $m_0$ where $m_0 > 2$ while $m$ stays below $1$). In `GPV` (p. 61), however,
  `(6.4)` is a structural assumption on $F$ over all smooth positive unit-mass densities on
  $\mathbb{T}^d$. Stating `hF_cond` universally over `ρ : SmoothPeriodic d` together with
  `ContinuousOn F (Set.Ioi 0)` implies both $\sup_{s \in (0, 1]} F(s) < \infty$ and
  $\inf_{s \ge 8} F(s) > -\infty$ (proved by testing 1D smooth periodic cosine-plateau densities
  lifted along coordinate $0$ when $d \ge 1$, and by constancy when $d = 0$), yielding a uniform
  data-only constant $C_0(F, C_F, m_0)$ with $\int m_0 F(\rho) \le C_0 + \frac{1}{2}\int \rho
  F(\rho)$.
- **Degenerate viscosity $\epsilon \ge 0$:** For the term $+\epsilon \int m_0 \Delta u = -\epsilon
  \int Dm_0 \cdot Du$, periodic integration by parts and the pointwise inequality
  $-\epsilon\,\partial_i m_0\,\partial_i u \le \frac{1}{4} m_0 |\partial_i u|^2 + \epsilon^2
  |\partial_i m_0|^2 / m_0$ (using $m_0 > 0$) absorb the gradient into $\frac{1}{2}\int m_0 |Du|^2$
  uniformly for all $\epsilon \ge 0$, including $\epsilon = 0$.
