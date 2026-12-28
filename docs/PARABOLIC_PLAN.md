# Periodic Heat Kernel and Linear Parabolic Toolkit Plan

Scope: design and deliverable breakdown for the periodic heat kernel, its $L^q$ and gradient-$L^q$ bounds, Duhamel's formula, classical parabolic maximum and comparison principles, and the linear Fokker–Planck solver with smooth drift on the torus $\mathbb{T}^d$, under the adopted hybrid torus model (`docs/TORUS_MODEL.md`, decision D1 in `pending_decisions.md`). Primary mathematical reference: L. C. Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`), §2.3 (pp. 44–64) and §7.1 (pp. 371–398).

---

## 1. What the Papers Need

### 1.1 Superquadratic and Subquadratic Gomes–Pimentel–Sánchez-Morgado Papers

Mapped in `paper_registry/ROADMAP.md` (Tracks A and B, Paper 4) and `paper_registry/analysis/GomesPimentelSanchezMorgado2015-2016.md`:
- **GPS 2016** (`gomesTimedependentMeanfieldGames2016a`), `literature/papers/GomesPimentelSanchezMorgado2016/super-April2015.tex`: superquadratic Hamiltonians on $[0, T] \times \mathbb{T}^d$, backward HJB / forward Fokker–Planck system (`eq:smfg`, lines 425–430):
  $$-u_t + H(x, Du) = \Delta u + g(m), \qquad m_t - \Delta m - \operatorname{div}(D_p H(x, Du)\,m) = 0,$$
  with smooth initial density $m(0, x) = m_0(x) \ge \bar m_0 > 0$, $\int_{\mathbb{T}^d} m_0 = 1$, and smooth terminal cost $u(T, x) = u_T(x)$ (Assumptions A1–A8, lines 155–290).
- **GPS 2015** (`gomesTimeDependentMeanFieldGames2015`), `literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex`: subquadratic Hamiltonians on $[0, T] \times \mathbb{T}^d$. GPS 2016 imports several foundational parabolic arguments by reference to GPS 2015.
- **Evans Adjoint Method** (`paper_registry/Evans2010Adjoint.toml`, citekey `E3` in GPS): nonlinear adjoint PDE testing without fundamental solutions of variable-coefficient operators.

Every linear parabolic / heat-kernel ingredient used across both papers, with exact TeX line numbers:

| # | Parabolic / Heat-Kernel Ingredient | GPS 2016 (`super-April2015.tex`) | GPS 2015 (`cpde_final.tex`) | Evans (`evansPartialDifferentialEquations2010`) |
|---|---|---|---|---|
| 1 | **Classical parabolic comparison / minimum principle** on $[0, T] \times \mathbb{T}^d$ for backward viscous HJB $-u_t + H(x, Du) - \epsilon \Delta u = g(m)$ via linear barrier $v_\delta(x, t) = u^\epsilon(x, t) + (M + \delta)(T - t)$ to obtain uniform lower bound $u \ge -C$ | Used in `plb` (lines 535–555) | Proposition `plest` (lines 809–841, barrier proof in lines 821–834) | §7.1.4 Theorem 8 (pp. 389–390) under time reversal $t \mapsto T - t$ |
| 2 | **Positivity and mass conservation for Fokker–Planck** $m_t - \Delta m - \operatorname{div}(b\,m) = 0$ with smooth drift $b = D_p H(x, Du)$ and $m_0 > 0$: $m > 0$ on $[0, T] \times \mathbb{T}^d$ and $\int_{\mathbb{T}^d} m(t, x)\,dx = 1$ | Used throughout (`plb` lines 535–555, `pehm` lines 557–568, `elsoe1` lines 570–580) | `plb` (lines 634–669), `pehm` (lines 712–763), `P41` (lines 845–865) | §7.1.4 Theorem 9 Remark p. 391 & §7.5 Problem 8; periodic divergence IBP |
| 3 | **Backward heat Duhamel representation & periodic heat kernel $L^q(\mathbb{T}^d)$ bound:** for $-u_t - \Delta u = f(x, t)$ on $\mathbb{T}^d \times (0, T)$ with $u(x, T) = u_T(x)$, $u(x, \tau) = (\Theta_{T-\tau} * u_T)(x) + \int_\tau^T (\Theta_{t-\tau} * f(\cdot, t))(x)\,dt$, combined with $\|\Theta_t\|_{L^q(\mathbb{T}^d)} \le C_{d,T}\,t^{-\frac{d}{2}(1 - 1/q)}$ and Hölder / Minkowski to prove $\|u(\cdot, t)\|_{L^\infty(\mathbb{T}^d)} \le C$ (`imphc0`) and $L^r(\mathbb{T}^d)$ bounds (`imphc`, `imphc2`, `lhw`, `imphk`) | Proposition `imphc0` (lines 460–472; proof lines 936–973, kernel bound at line 952); Corollary `cor:cor2sec84` (lines 438–456) | `etreze`/`ecatorze` (lines 678–700); Proposition `imphc0` (lines 1454–1517, kernel bound at line 1491); `imphc` (lines 1519–1536); `imphc2` (lines 1538–1548); `lhw` & `imphk` (lines 2338–2387) | §2.3.1a Definition & Lemma (p. 46), §2.3.1b Theorem 1 (p. 47), §2.3.1c eq. (13) & Theorem 2 (pp. 49–50) |
| 4 | **Periodic heat kernel gradient $L^q(\mathbb{T}^d)$ bound & differentiated Duhamel:** $\nabla_x u(x, \tau) = (\nabla_x \Theta_{T-\tau} * u_T)(x) + \int_\tau^T (\nabla_x \Theta_{t-\tau} * f(\cdot, t))(x)\,dt$ with $\|\nabla_x \Theta_t\|_{L^q(\mathbb{T}^d)} \le C_d\,t^{-\frac{1}{2} - \frac{d}{2}(1 - 1/q)}$ ($t - \tau$ integrable when $\frac{1}{2} + \frac{d}{2p} < 1$, i.e. $p > d/2$) to bootstrap $f = g(m) - H(x, Du) \in L^\infty_t L^p_x \implies Du \in L^\infty_{t,x}$ and higher regularity | Proof of `teo:sec12` / `teo:intro2` (lines 497–524, iterative gain in integrability of $m$ and $Du$ up to $L^\infty$) | Section 10 bootstrap (`teo1sec13`, lines 1946–2045, where `ADJ1` is $\rho_t - \Delta \rho = 0$ with terminal/initial concentration, lines 1965–1971); Ladyženskaja–Solonnikov–Ural'ceva replacement path noted in `GomesPimentelSanchezMorgado2015-2016.md` §3 | §2.3.1c Theorem 2 (p. 50) + Young's convolution inequality on $\mathbb{T}^d$ |
| 5 | **Linear Fokker–Planck / adjoint PDE solver with smooth drift:** forward problem $\rho_t - \Delta \rho - \operatorname{div}(b(t, x)\,\rho) = 0$ on $(\tau, T) \times \mathbb{T}^d$ with smooth drift $b(t, x) = D_p H(x, Du(x, t))$, preserving smoothness, positivity $\rho > 0$, and unit mass $\int_{\mathbb{T}^d} \rho(t, x)\,dx = 1$, paired against backward HJB / differentiated HJB via space-time integration by parts | Section 6 `ADJ2` (lines 1049–1057), `cram11` (lines 1058–1071), `cram12` (lines 1073–1085), `pram1` (lines 1090–1141, testing with $\nu \rho^{\nu-1}$), `uReg1` Steps 3–4 (lines 1143–1224, Lipschitz bound for $u$) | `ADJw` (lines 2394–2405), `c8p` (lines 2407–2422), `p8p3` (lines 2424–2452) | §7.1.1–7.1.3 Theorems 1–7 (pp. 376–388) or periodic Duhamel contraction in $C([0, T]; C^k(\mathbb{T}^d))$ |

### 1.2 Other Registered Time-Dependent Papers

Checked against `paper_registry/analysis/TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md` and `paper_registry/ROADMAP.md`:
- **Gomes–Üçer 2026** (`GomesUcer2026`, first-order variational-inequality / $BV$ MFG): does **not** use the heat kernel or parabolic Duhamel; its regularized monotone VI lives on isotropic cylinder Sobolev spaces $W^{1,\gamma}((0, T) \times \mathbb{T}^d)$, though its regularized comparison lower bound (`prop:uepsi-lower-bound-A`) is a weak-form cousin of Group P1.
- **Ferreira–Gomes–Tada 2021** (`FerreiraGomesTada2021`, degenerate $a^{ij}(x) \succeq 0$ in $H^{2k}$): uses degenerate second-order operators $u_t + a_{ij} u_{x_i x_j} - \dots = 0$. Stating Group P1's classical maximum/comparison principles for **positive-semidefinite** symmetric $a^{ij}(t, x) \succeq 0$ (rather than requiring strict uniform parabolicity $\theta > 0$) covers degenerate operators and $\epsilon \downarrow 0$ viscous limits at zero extra proof cost.

---

## 2. Existing Coverage in Mathlib, `lean/`, and Read-Only Siblings

Confirmed by direct search of `.lake/packages/mathlib/Mathlib`, this clone's `lean/`, `main`'s `lean/`, `.lake/packages/TauCeti`, and the read-only sibling repositories.

### 2.1 Pinned Mathlib (`.lake/packages/mathlib/Mathlib`)

Mathlib has **no** heat equation, heat kernel, parabolic PDE, Duhamel formula, or PDE maximum principle, **but** already contains strong analytical building blocks that shorten the periodic theory dramatically:
- **Gaussian integrals & Fourier transform** (`Mathlib/Analysis/SpecialFunctions/Gaussian/`):
  - `GaussianIntegral.lean`: `integral_gaussian` (line 210), `integrable_exp_neg_mul_sq` (line 115), `integrable_rpow_mul_exp_neg_mul_sq` (line 96), `rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg` (line 57).
  - `FourierTransform.lean`: `fourierIntegral_gaussian` (line 201), `fourier_gaussian_pi'` (line 208), `fourier_gaussian_pi` (line 228), `integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace` (line 251).
  - `PoissonSummation.lean`: `Complex.tsum_exp_neg_quadratic` (line 84), `Complex.tsum_exp_neg_mul_int_sq` (line 115), `Real.tsum_exp_neg_mul_int_sq` (line 120), `tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact` (line 66).
    - *Key shortcut:* Evaluating `Complex.tsum_exp_neg_quadratic` at $a = 4\pi t > 0$ and $b = i s$ immediately gives the 1D Poisson-summation identity between the periodized Gaussian and its Fourier series on $\mathbb{T}^1$!
- **Fourier series on `AddCircle` and `UnitAddTorus`** (`Mathlib/Analysis/Fourier/`):
  - `AddCircle.lean`: `AddCircle.haarAddCircle` (line 85), `fourier` (line 123), `fourierCoeff` (line 299), `hasSum_fourier_series_of_summable` (line 510), `span_fourier_closure_eq_top` (line 428), `tsum_sq_fourierCoeff` (Parseval, line 572).
  - `AddCircleMulti.lean`: `UnitAddTorus.mFourier` (line 50), `UnitAddTorus.mFourierCoeff`, `UnitAddTorus.span_mFourier_closure_eq_top` (line 135), `UnitAddTorus.measurePreserving_equivPiIoc` (line 170).
  - `PoissonSummation.lean`: `Real.tsum_eq_tsum_fourier_of_rpow_decay` (line 201), `SchwartzMap.tsum_eq_tsum_fourier` (line 215).
- **Differentiation under the integral sign & convolution**:
  - `Analysis/Calculus/ParametricIntegral.lean`: `hasFDerivAt_integral_of_dominated_of_fderiv_le` (line 206), `hasDerivAt_integral_of_dominated_loc_of_deriv_le` (line 284).
  - `Analysis/Convolution.lean`: `ConvolutionExists` (line 160), `HasCompactSupport.contDiff_convolution_left` / `_right`.
- **Local extrema, compactness, contraction, and ODE / Grönwall**:
  - `Analysis/Calculus/LocalExtr/Basic.lean`: `IsLocalMax.fderiv_eq_zero` (line 191), `IsLocalMin.fderiv_eq_zero` (line 181), `IsLocalMax.hasDerivAt_eq_zero`, `IsMaxOn.hasDerivWithinAt_nonpos` / `IsLocalMaxOn.hasFDerivWithinAt_nonpos` (line 104).
  - `Topology/MetricSpace/Contracting.lean`: `ContractingWith.exists_fixedPoint` (line 97), `ContractingWith.efixedPoint_isFixedPt` (line 116).
  - `Analysis/ODE/Gronwall.lean`: `le_gronwallBound_of_liminf_deriv_right_le` (line 112), `eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right` (line 143).

### 2.2 Project Library (`lean/` in `PARABOLIC-PLAN` Snapshot and on `main`)

- **Hybrid torus infrastructure** (`lean/AnalysisBase/Domains/`, promoted to `lean/AnalysisBase/Spec/Domains/Torus.lean` on `main`):
  - `TorusModel.lean`: `torusMeasure` (line 25), `IsPeriodic` (line 28), `translate_eLpNorm` (line 38), `torusTranslate_isometry` (line 51), `periodic_ibp_1d` (line 63), `periodic_ibp_line` (line 87), `euclideanCell` (line 179), `torusQuotient` (line 197), `integral_lift` (line 200), `fourier_lift` (line 213), `quotient_eLpNorm` (line 257), `partialDeriv` (`Spec/Domains/Torus.lean:31` on `main`).
  - `TorusWeakDerivative.lean`: `torusSection` (line 26), `SmoothPeriodic` (line 30), `SmoothPeriodic.toTorus` (line 39), `SmoothPeriodic.derivToTorus` (line 43), `continuous_boundedOn_cell` (line 47), `HasWeakDeriv`.
  - `PeriodicConvolution.lean`: `eLpNorm_section` (line 203), `memLp_section_iff` (line 210), `tsum_eLpNorm_one` (line 223), `young_periodic` (`‖k ★ g‖_{L^r(𝕋^d)} ≤ ‖k‖_{L^p(𝕋^d)} ‖g‖_{L^q(𝕋^d)}` for $1/p + 1/q = 1 + 1/r$), `young_periodic_L1`.
  - `TorusSmoothing.lean` & `Sobolev/TorusDensity.lean`: `smoothPeriodic_convolution` (line 73), `contDiff_convolution_lift` (line 168), `torusSmoothKernel` (line 290).
  - `Sobolev/TorusFourier.lean` (on `main`): `torus_mFourierCoeff_gradient` (line 200), `torus_gradient_parseval` (line 325), `torus_h1_fourier_characterization` (line 364), `torus_poincare_sharp_l2` (line 489).
- **Space-time cylinder & $L^p$ tools**:
  - `Sobolev/Cylinder.lean` & `CylinderGreen.lean`: `cylinderMeasure` (line 30), `CylinderLp` (line 34), `cylinder_fubini` (line 54), `C1PeriodicTest` (line 64), `green_c1` (line 115), `periodic_cell_integration_by_parts_c1` (line 372), `spatial_green_c1` (line 422).
  - `Lp/Lyapunov.lean`, `Lp/Holder.lean`, `Lp/MinkowskiIntegral.lean`, `Lp/MinkowskiIntegralTop.lean` (on `main`): `eLpNorm_lyapunov` (line 29), `eLpNorm_smul_le_mul_eLpNorm_on` (line 25), `lintegral_Lp_lintegral_le` (line 73), `eLpNorm_lintegral_le` (line 78, Minkowski's integral inequality for $1 \le p \le \infty$ — directly yields Duhamel time-integral $L^q(\mathbb{T}^d)$ bounds!).
- **Elliptic PDE (`main` only, not yet in `PARABOLIC-PLAN` snapshot)**:
  - `PDEBase/Elliptic/WeakMaximumPrinciple.lean` (adapted from `EllipticPDE`): private helpers `isLocalMax_deriv2_nonpos` (line 43) and `isLocalMax_fderiv_fderiv_nonpos` (line 89), plus public `weak_maximum_principle` (line 582), `weak_maximum_principle_nonneg_zeroth_order` (line 640), and `classical_dirichlet_uniqueness` (line 717). The Hessian-trace sign argument (`trace_mul_nonpos_of_posSemidef` via `Matrix.IsHermitian.eigenvectorBasis`) transfers directly to the spatial slice of Group P1.

### 2.3 Pinned External Packages and Read-Only Siblings

- **`TauCeti`** (`.lake/packages/TauCeti`): empty placeholder (`0` `.lean` files).
- **`stationary MFG`** (`310` files, Lean v4.30.0-rc2, approved for idea/adaptation reference under `plan.md` §14): stationary only; no parabolic, heat-kernel, or Duhamel code (`StationaryMFG/Periodic/Mollifier1D.lean:118` `periodicMollifier1D_eq_tsum` illustrates 1D $\mathbb{Z}$-periodization).
- **`WeakStrongUniqueness`** (`71` files, Lean v4.30.0-rc2):
  - `WeakStrongMFG/IntegrationByParts.lean`: `periodicLaplacian` (line 150), `integral_mul_laplacian_eq_neg_inner` (line 199), `periodicIntegral_periodicLaplacian_eq_zero` (line 272), `periodicIntegral_mul_divergence_add_inner_eq_zero` (line 338), `integral_laplacian_mul_comm` (line 377).
  - `WeakStrongMFG/TimeDependent/Defs.lean`, `Mollifier.lean`, `Uniqueness.lean`: `SmoothPeriodicST` (line 199), `timeConvST` (one-sided compactly supported mollifier for weak-strong uniqueness, **not** a heat kernel or parabolic solver).
- **`DeGiorgi`** (`94` files) and **`LpSpaces`** (`87` files): elliptic De Giorgi and $L^p$ spaces only; zero parabolic or heat-kernel declarations.
- **`NavierStokesAndEuler`** (`2,659` files): contains bespoke 3D/cylinder heat-semigroup and Volterra Duhamel files (`Euler/GaussianCylinderHeat.lean`, `Euler/DuhamelEquation.lean`, `Euler/VolterraFixedPoint.lean`), **but is not an approved dependency or porting source in `plan.md` §14** and must **not** be imported or copied. We build cleanly from Mathlib + `AnalysisBase`.

---

## 3. Proposed Exact Lean 4 Statements (Compiled Against Pinned Mathlib)

All declarations below were compiled together in an external scratch file against `~/WorkLocal/lean4mfg/delegated/PARABOLIC-PLAN` (`lake env lean`, `set_option autoImplicit false`) with zero errors and only the expected `declaration uses 'sorry'` warnings.

### 3.1 Setting and `Spec/` Minimality Choices (`plan.md` §14 & Hybrid Torus Model D1)

1. **Hybrid torus representation (`docs/TORUS_MODEL.md`):**
   - Classical space-time functions take the curried Euclidean form `u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` with spatial $\mathbb{Z}^d$-periodicity `IsPeriodic (u t)` (`AnalysisBase.Domains.IsPeriodic`), matching `C1PeriodicTest` and `PDEBase.Elliptic.WeakMaximumPrinciple`.
   - Spatial $L^q(\mathbb{T}^d)$ norms are measured natively on `UnitAddTorus (Fin d)` with `torusMeasure d` via the measurable section `torusSection d : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)` (identically equal to cell $L^q$ norms by `PeriodicConvolution.eLpNorm_section`).
   - Exponents $1 - 1/q$ for `q : ℝ≥0∞` ($1 \le q \le \infty$) are written `1 - (q⁻¹).toReal`, avoiding any $1/0 = 0$ convention at $q = \top$ (`(⊤⁻¹).toReal = (0 : ℝ≥0∞).toReal = 0`).
2. **Non-vacuity at time endpoints (`AGENTS.md`):**
   - Regularity (`DifferentiableAt ℝ (fun s => u s x) t` and `ContDiff ℝ 2 (u t)`) and pointwise PDE inequalities are required **only on the open interval `t ∈ Ioo 0 T`**, paired with joint continuity `ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ)`. Every `deriv` and `fderiv` in the statement is evaluated strictly inside `Ioo 0 T` where two-sided differentiability is hypothesized; extension to $t = T$ follows by continuity as $t' \uparrow T$.
3. **New `Spec/` definitions (owner approval required):**
   - **Group P1 (First Useful Group) needs ZERO new `Spec/` definitions:** derivatives use Mathlib's `deriv`, `fderiv ℝ`, `EuclideanSpace.single i 1`, and existing `AnalysisBase.Domains.partialDeriv` and `IsPeriodic`.
   - **Group P2 needs ONE unavoidable `Spec/` definition, `PDEBase.Parabolic.periodicHeatKernel`**, proposed for `lean/PDEBase/Spec/Parabolic/HeatKernel.lean`, because challenge statements for the heat kernel's PDE, Fourier expansion, semigroup property, $L^q$ bounds, gradient-$L^q$ bounds, and Duhamel formula must name the concrete kernel without unfolding its lattice sum in every theorem signature.

### 3.2 First Useful Group — Group P1: Classical Periodic Parabolic Maximum, Comparison, Uniqueness, and Fokker–Planck Positivity (`PDEBase/Parabolic`, 0 new `Spec/` definitions)

 Group P1 has **zero unproved dependencies** and immediately unlocks GPS Milestone M1 (`GomesPimentelSanchezMorgado2015-2016.md` §4: `plest`, uniqueness, and $m > 0$ / $\rho > 0$). Notice that all four maximum/comparison/uniqueness theorems require only **positive-semidefinite** $a^{ij}(t, x) \succeq 0$ (because Evans's parabolic perturbation $u^\varepsilon(t, x) = u(t, x) - \varepsilon t$ is purely temporal), covering $-\Delta$, $-\epsilon\Delta$ for all $\epsilon \ge 0$, and degenerate diffusions simultaneously.

```lean
import Mathlib
import AnalysisBase.Domains.TorusWeakDerivative

set_option autoImplicit false

open MeasureTheory Set Filter Topology Function
open scoped ENNReal ContDiff BigOperators
open AnalysisBase.Domains

noncomputable section

namespace PDEBase.Parabolic

/-- **Periodic parabolic weak maximum and minimum principle (`c ≡ 0`)**
(Evans, *Partial Differential Equations*, 2nd ed., §7.1.4, Theorem 8, pp. 389–390, on `𝕋^d`).
For `0 < T` and symmetric positive-semidefinite second-order coefficients `a t x`, any classical
`ℤ^d`-periodic subsolution (resp. supersolution) on `(0, T) × ℝ^d` continuous on `[0, T] × ℝ^d`
attains its global maximum (resp. minimum) at `t = 0`. -/
theorem periodic_parabolic_weak_maximum_principle {d : ℕ} (hd : 0 < d) {T : ℝ} (hT : 0 < T)
    {a : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    (hsymm : ∀ t ∈ Ioo 0 T, ∀ x i j, a t x i j = a t x j i)
    (hdeg : ∀ t ∈ Ioo 0 T, ∀ x (ξ : Fin d → ℝ),
      0 ≤ ∑ i : Fin d, ∑ j : Fin d, a t x i j * ξ i * ξ j)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (huc : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Icc 0 T, IsPeriodic (u t))
    (hut : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s => u s x) t)
    (hux : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (u t)) :
    ((∀ t ∈ Ioo 0 T, ∀ x,
        deriv (fun s => u s x) t -
          (∑ i : Fin d, ∑ j : Fin d,
            a t x i j *
              fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) +
          (∑ i : Fin d, b t x i * partialDeriv i (u t) x) ≤ 0) →
      (∃ y : EuclideanSpace ℝ (Fin d), ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ u 0 y) ∧
        sSup (Function.uncurry u '' (Icc 0 T ×ˢ univ)) = sSup (u 0 '' univ)) ∧
    ((∀ t ∈ Ioo 0 T, ∀ x,
        0 ≤ deriv (fun s => u s x) t -
          (∑ i : Fin d, ∑ j : Fin d,
            a t x i j *
              fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) +
          (∑ i : Fin d, b t x i * partialDeriv i (u t) x)) →
      (∃ y : EuclideanSpace ℝ (Fin d), ∀ t ∈ Icc 0 T, ∀ x, u 0 y ≤ u t x) ∧
        sInf (Function.uncurry u '' (Icc 0 T ×ˢ univ)) = sInf (u 0 '' univ)) := by
  sorry

/-- **Periodic parabolic weak maximum and minimum principle for `c ≥ 0`**
(Evans, *Partial Differential Equations*, 2nd ed., §7.1.4, Theorem 9, pp. 390–391, on `𝕋^d`). -/
theorem periodic_parabolic_weak_maximum_principle_nonneg_zeroth_order {d : ℕ} (hd : 0 < d)
    {T : ℝ} (hT : 0 < T)
    {a : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsymm : ∀ t ∈ Ioo 0 T, ∀ x i j, a t x i j = a t x j i)
    (hdeg : ∀ t ∈ Ioo 0 T, ∀ x (ξ : Fin d → ℝ),
      0 ≤ ∑ i : Fin d, ∑ j : Fin d, a t x i j * ξ i * ξ j)
    (hc_nonneg : ∀ t ∈ Ioo 0 T, ∀ x, 0 ≤ c t x)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (huc : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Icc 0 T, IsPeriodic (u t))
    (hut : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s => u s x) t)
    (hux : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (u t)) :
    ((∀ t ∈ Ioo 0 T, ∀ x,
        deriv (fun s => u s x) t -
          (∑ i : Fin d, ∑ j : Fin d,
            a t x i j *
              fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) +
          (∑ i : Fin d, b t x i * partialDeriv i (u t) x) +
          c t x * u t x ≤ 0) →
      (∃ y : EuclideanSpace ℝ (Fin d), ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ max (u 0 y) 0) ∧
        sSup (Function.uncurry u '' (Icc 0 T ×ˢ univ)) ≤
          sSup ((fun y => max (u 0 y) 0) '' univ)) ∧
    ((∀ t ∈ Ioo 0 T, ∀ x,
        0 ≤ deriv (fun s => u s x) t -
          (∑ i : Fin d, ∑ j : Fin d,
            a t x i j *
              fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) +
          (∑ i : Fin d, b t x i * partialDeriv i (u t) x) +
          c t x * u t x) →
      (∃ y : EuclideanSpace ℝ (Fin d), ∀ t ∈ Icc 0 T, ∀ x, -max (-u 0 y) 0 ≤ u t x) ∧
        -sSup ((fun y => max (-u 0 y) 0) '' univ) ≤
          sInf (Function.uncurry u '' (Icc 0 T ×ˢ univ))) := by
  sorry

/-- **Periodic parabolic comparison principle with lower-bounded zeroth-order coefficient**
(Evans, *Partial Differential Equations*, 2nd ed., §7.1.4, Remark p. 391 and §7.5 Problem 8, via
`w(t, x) = exp(-Λ t) (u(t, x) - v(t, x))`). Applies even when `c` takes negative values, such as
`c = -div b` in the Fokker–Planck equation. -/
theorem periodic_parabolic_comparison {d : ℕ} (hd : 0 < d) {T : ℝ} (hT : 0 < T)
    {a : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsymm : ∀ t ∈ Ioo 0 T, ∀ x i j, a t x i j = a t x j i)
    (hdeg : ∀ t ∈ Ioo 0 T, ∀ x (ξ : Fin d → ℝ),
      0 ≤ ∑ i : Fin d, ∑ j : Fin d, a t x i j * ξ i * ξ j)
    (hc_lb : ∃ Λ : ℝ, ∀ t ∈ Ioo 0 T, ∀ x, -Λ ≤ c t x)
    {u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (huc : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hvc : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hu_per : ∀ t ∈ Icc 0 T, IsPeriodic (u t))
    (hv_per : ∀ t ∈ Icc 0 T, IsPeriodic (v t))
    (hut : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s => u s x) t)
    (hvt : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s => v s x) t)
    (hux : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (u t))
    (hvx : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (v t))
    (hinit : ∀ x, u 0 x ≤ v 0 x)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x,
      deriv (fun s => u s x) t -
        (∑ i : Fin d, ∑ j : Fin d,
          a t x i j *
            fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) +
        (∑ i : Fin d, b t x i * partialDeriv i (u t) x) +
        c t x * u t x ≤
      deriv (fun s => v s x) t -
        (∑ i : Fin d, ∑ j : Fin d,
          a t x i j *
            fderiv ℝ (fderiv ℝ (v t)) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) +
        (∑ i : Fin d, b t x i * partialDeriv i (v t) x) +
        c t x * v t x) :
    ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ v t x := by
  sorry

/-- **Classical uniqueness for linear periodic parabolic equations**
(Evans, *Partial Differential Equations*, 2nd ed., §2.3.3 Theorem 5, p. 57, and §7.1.4). -/
theorem periodic_parabolic_uniqueness {d : ℕ} (hd : 0 < d) {T : ℝ} (hT : 0 < T)
    {a : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {c f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsymm : ∀ t ∈ Ioo 0 T, ∀ x i j, a t x i j = a t x j i)
    (hdeg : ∀ t ∈ Ioo 0 T, ∀ x (ξ : Fin d → ℝ),
      0 ≤ ∑ i : Fin d, ∑ j : Fin d, a t x i j * ξ i * ξ j)
    (hc_lb : ∃ Λ : ℝ, ∀ t ∈ Ioo 0 T, ∀ x, -Λ ≤ c t x)
    {u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (huc : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hvc : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hu_per : ∀ t ∈ Icc 0 T, IsPeriodic (u t))
    (hv_per : ∀ t ∈ Icc 0 T, IsPeriodic (v t))
    (hut : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s => u s x) t)
    (hvt : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s => v s x) t)
    (hux : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (u t))
    (hvx : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (v t))
    (hinit : ∀ x, u 0 x = v 0 x)
    (hu_pde : ∀ t ∈ Ioo 0 T, ∀ x,
      deriv (fun s => u s x) t -
        (∑ i : Fin d, ∑ j : Fin d,
          a t x i j *
            fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) +
        (∑ i : Fin d, b t x i * partialDeriv i (u t) x) +
        c t x * u t x = f t x)
    (hv_pde : ∀ t ∈ Ioo 0 T, ∀ x,
      deriv (fun s => v s x) t -
        (∑ i : Fin d, ∑ j : Fin d,
          a t x i j *
            fderiv ℝ (fderiv ℝ (v t)) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) +
        (∑ i : Fin d, b t x i * partialDeriv i (v t) x) +
        c t x * v t x = f t x) :
    ∀ t ∈ Icc 0 T, ∀ x, u t x = v t x := by
  sorry

/-- **Quantitative positivity for classical periodic Fokker–Planck supersolutions.**
If `∂_t ρ - Δρ - div_x(b ρ) ≥ 0` on `(0, T) × ℝ^d` with `|div_x b(t, x)| ≤ M` and
`ρ(0, x) ≥ δ ≥ 0`, then `ρ(t, x) ≥ exp(-M t) * δ` for all `(t, x) ∈ [0, T] × ℝ^d`. In particular,
strictly positive initial data `δ > 0` yields strictly positive `ρ > 0` on `[0, T] × 𝕋^d`. -/
theorem periodic_fokker_planck_positivity {d : ℕ} (hd : 0 < d) {T : ℝ} (hT : 0 < T)
    {b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hb_reg : ∀ t ∈ Ioo 0 T, ∀ i : Fin d, ContDiff ℝ 1 (fun x => b t x i))
    (hdiv_bdd : ∀ t ∈ Ioo 0 T, ∀ x,
      |∑ i : Fin d, partialDeriv i (fun y => b t y i) x| ≤ M)
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρc : ContinuousOn (Function.uncurry ρ) (Icc 0 T ×ˢ univ))
    (hρ_per : ∀ t ∈ Icc 0 T, IsPeriodic (ρ t))
    (hρt : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s => ρ s x) t)
    (hρx : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (ρ t))
    (hinit : ∀ x, δ ≤ ρ 0 x)
    (hfp : ∀ t ∈ Ioo 0 T, ∀ x,
      0 ≤ deriv (fun s => ρ s x) t -
        (∑ i : Fin d, partialDeriv i (partialDeriv i (ρ t)) x) -
        (∑ i : Fin d, partialDeriv i (fun y => b t y i * ρ t y) x)) :
    ∀ t ∈ Icc 0 T, ∀ x, Real.exp (-M * t) * δ ≤ ρ t x := by
  sorry
```

*Proof sketch for `periodic_fokker_planck_positivity` (no Harnack inequality needed):* expanding $\operatorname{div}_x(b\rho) = b \cdot \nabla_x\rho + (\operatorname{div}_x b)\rho$ via `hb_reg` gives $\partial_t\rho - \Delta\rho - b\cdot\nabla_x\rho - (\operatorname{div}_x b)\rho \ge 0$ with $c = -\operatorname{div}_x b \ge -M$. First apply `periodic_parabolic_comparison` with $u \equiv 0$, $v = \rho$ to get $\rho \ge 0$ on $[0, T] \times \mathbb{R}^d$. Then $w(t, x) := e^{M t}\rho(t, x)$ satisfies $\partial_t w - \Delta w - b\cdot\nabla_x w = (M + \operatorname{div}_x b)w \ge 0$ ($c \equiv 0$ supersolution!), so `periodic_parabolic_weak_maximum_principle` gives $w(t, x) \ge \inf_y \rho(0, y) \ge \delta$, i.e. $\rho(t, x) \ge e^{-M t}\delta$.

### 3.3 Independent Second Root — Group P2: Periodic Heat Kernel and $L^q$ / Gradient-$L^q$ Bounds (`PDEBase/Parabolic`, 1 Proposed `Spec/` Definition)

Group P2 is also independent of Group P1 and can be worked in parallel once `periodicHeatKernel` is approved in `PDEBase/Spec/Parabolic/HeatKernel.lean`.

```lean
/-- **Proposed `Spec/` definition (`PDEBase/Spec/Parabolic/HeatKernel.lean`).**
The periodic heat kernel on `ℝ^d / ℤ^d` (for `t > 0`, and `0` for `t ≤ 0`), defined as the `ℤ^d`
periodization of Evans's fundamental solution `(4πt)^(-d/2) exp(-‖x‖² / (4t))`
(Evans, *Partial Differential Equations*, 2nd ed., §2.3.1a, p. 46). -/
def periodicHeatKernel (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < t then
    (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
      ∑' k : Fin d → ℤ,
        Real.exp (-‖x + WithLp.toLp 2 (fun i => (k i : ℝ))‖ ^ 2 / (4 * t))
  else 0

/-- **Positivity, periodicity, and space-time smoothness of the periodic heat kernel.** -/
theorem periodicHeatKernel_pos_periodic_and_smooth (d : ℕ) :
    (∀ t > 0, ∀ x, 0 < periodicHeatKernel d t x) ∧
    (∀ t : ℝ, IsPeriodic (periodicHeatKernel d t)) ∧
    ContDiffOn ℝ ∞ (Function.uncurry (periodicHeatKernel d)) (Ioi (0 : ℝ) ×ˢ univ) := by
  sorry

/-- **Unit mass on `𝕋^d` and Fourier / Poisson-summation expansion of the periodic heat kernel**
(via `Complex.tsum_exp_neg_quadratic` and `integral_gaussian`). -/
theorem periodicHeatKernel_unit_mass_and_fourier (d : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ x : UnitAddTorus (Fin d),
        periodicHeatKernel d t (torusSection d x) ∂torusMeasure d = 1) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      HasSum
        (fun n : Fin d → ℤ =>
          Real.exp (-4 * Real.pi ^ 2 * (∑ i : Fin d, (n i : ℝ) ^ 2) * t) *
            Real.cos (2 * Real.pi * ∑ i : Fin d, (n i : ℝ) * x i))
        (periodicHeatKernel d t x)) := by
  sorry

/-- **The periodic heat kernel solves the heat equation on `(0, ∞) × ℝ^d`**
(Evans, *Partial Differential Equations*, 2nd ed., §2.3.1a, pp. 45–46). -/
theorem periodicHeatKernel_solves_heat_eq (d : ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s => periodicHeatKernel d s x) t =
      ∑ i : Fin d, partialDeriv i (partialDeriv i (periodicHeatKernel d t)) x := by
  sorry

/-- **`L^q(𝕋^d)` bounds for the periodic heat kernel (`1 ≤ q ≤ ∞`)**
(GPS 2016 `super-April2015.tex:952`, GPS 2015 `cpde_final.tex:1491`).
Provides both the sharp all-time bound `(1 + (4πt)^(-1/2))^(d(1 - 1/q))` for all `t > 0` and the
finite-horizon scaling `C_{d,T} t^(-(d/2)(1 - 1/q))` on `(0, T]`. -/
theorem periodicHeatKernel_eLpNorm_le (d : ℕ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    (∀ t > 0,
      eLpNorm (fun x : UnitAddTorus (Fin d) => periodicHeatKernel d t (torusSection d x))
        q (torusMeasure d) ≤
      ENNReal.ofReal ((1 + (4 * Real.pi * t) ^ (-(1 : ℝ) / 2)) ^
        ((d : ℝ) * (1 - (q⁻¹).toReal)))) ∧
    (∀ {T : ℝ}, 0 < T →
      ∃ C > 0, ∀ t ∈ Ioc 0 T,
        eLpNorm (fun x : UnitAddTorus (Fin d) => periodicHeatKernel d t (torusSection d x))
          q (torusMeasure d) ≤
        ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 * (1 - (q⁻¹).toReal)))) := by
  sorry

/-- **Global gradient `L^q(𝕋^d)` bound for the periodic heat kernel (`1 ≤ q ≤ ∞`, all `t > 0`).**
Because spatial differentiation annihilates the `n = 0` Fourier mode, the scaling
`C_d t^(-1/2 - (d/2)(1 - 1/q))` holds globally for all `t > 0` with `C` depending only on `d`. -/
theorem periodicHeatKernel_fderiv_eLpNorm_le {d : ℕ} (hd : 0 < d) :
    ∃ C > 0, ∀ {q : ℝ≥0∞}, 1 ≤ q → ∀ {t : ℝ}, 0 < t →
      eLpNorm
        (fun x : UnitAddTorus (Fin d) =>
          fderiv ℝ (periodicHeatKernel d t) (torusSection d x))
        q (torusMeasure d) ≤
      ENNReal.ofReal (C * t ^ (-(1 : ℝ) / 2 - (d : ℝ) / 2 * (1 - (q⁻¹).toReal))) := by
  sorry

end PDEBase.Parabolic
```

*Proof architecture for Group P2 (1D factorization + Poisson summation):*
Factor $\Theta_t(x) = \prod_{i=1}^d \vartheta_1(t, x_i)$ where $\vartheta_1(t, s) = (4\pi t)^{-1/2} \sum_{k \in \mathbb{Z}} e^{-(s+k)^2/(4t)}$.
1. By `Complex.tsum_exp_neg_quadratic` at $a = 4\pi t$, $b = i s$, $\vartheta_1(t, s) = 1 + 2\sum_{n=1}^\infty e^{-4\pi^2 n^2 t}\cos(2\pi n s)$.
2. Because all Fourier coefficients $e^{-4\pi^2 n^2 t}$ are positive, $0 < \vartheta_1(t, s) \le \vartheta_1(t, 0) \le 1 + 2\int_0^\infty e^{-4\pi^2 y^2 t}\,dy = 1 + (4\pi t)^{-1/2}$. Interpolating $\|\Theta_t\|_{L^1(\mathbb{T}^d)} = 1$ (`integral_gaussian` + `PeriodicConvolution.sum_restrict_cell`) with $\|\Theta_t\|_{L^\infty(\mathbb{T}^d)} \le (1 + (4\pi t)^{-1/2})^d$ yields `periodicHeatKernel_eLpNorm_le` with an **explicit constant** in ~30 lines!
3. Similarly, $\|\partial_s \vartheta_1(t, \cdot)\|_{L^1((0,1])} \le \int_{\mathbb{R}} (4\pi t)^{-1/2} \frac{|y|}{2t} e^{-y^2/(4t)}\,dy = (\pi t)^{-1/2}$ on the spatial side, while for $t \ge 1$ the Fourier series gives $|\partial_s \vartheta_1(t, s)| \le C e^{-4\pi^2 t}$; combining $t \in (0, 1]$ and $t \ge 1$ across the $d$-fold product yields `periodicHeatKernel_fderiv_eLpNorm_le` globally for all $t > 0$.

---

## 4. Deliverable Groups (2–6 Results Each, Smallest Useful First)

All four core parabolic groups belong to chapter **`PDEBase/Parabolic`** (*Linear Parabolic Equations* in Part IB of `book/structure.toml`). Downstream MFG-specific adjoint/bootstrap corollaries belong to **`MFG/Estimates`** (*A Priori Estimates for MFG* in Part II of `book/structure.toml`) or `examples/GomesPimentelSanchezMorgado2016/`.

### Group P1 — Classical Periodic Parabolic Maximum, Comparison, and Positivity (`PDEBase/Parabolic`, 5 results)
- **Proposed module:** `lean/PDEBase/Parabolic/MaximumPrinciple.lean`
- **New `Spec/` definitions:** None (`0`).
- **Dependencies:** Mathlib + `AnalysisBase.Domains.TorusWeakDerivative` (reusing the 1D/Hessian sign pattern of `PDEBase.Elliptic.WeakMaximumPrinciple`).
- **Results (5):**
  1. `periodic_parabolic_weak_maximum_principle` ($c \equiv 0$, Evans §7.1.4 Theorem 8, pp. 389–390).
  2. `periodic_parabolic_weak_maximum_principle_nonneg_zeroth_order` ($c \ge 0$, Evans §7.1.4 Theorem 9, pp. 390–391).
  3. `periodic_parabolic_comparison` (lower-bounded $c \ge -\Lambda$, Evans §7.1.4 Remark p. 391 & §7.5 Problem 8).
  4. `periodic_parabolic_uniqueness` (uniqueness of classical solutions on $[0, T] \times \mathbb{T}^d$).
  5. `periodic_fokker_planck_positivity` (exponential positivity lower bound $\rho(t, x) \ge e^{-Mt}\delta$ for Fokker–Planck supersolutions).
- **Unlocks:** GPS Milestone M1 (`plest` lower bound on $u$ via $t \mapsto T - t$, $m > 0$, $\rho > 0$, classical PDE uniqueness).

### Group P2 — Periodic Heat Kernel Core and $L^q$ / Gradient-$L^q$ Bounds (`PDEBase/Parabolic`, 5 results + 1 `Spec/` def)
- **Proposed modules:** `lean/PDEBase/Spec/Parabolic/HeatKernel.lean` (`periodicHeatKernel`) and `lean/PDEBase/Parabolic/HeatKernel.lean`.
- **New `Spec/` definitions:** `periodicHeatKernel` (`1`, owner approval required before creating challenges).
- **Dependencies:** Mathlib (`Complex.tsum_exp_neg_quadratic`, `integral_gaussian`) + `AnalysisBase.Domains.PeriodicConvolution` + `AnalysisBase.Lp.Lyapunov`. Independent of Group P1.
- **Results (5):**
  1. `periodicHeatKernel_pos_periodic_and_smooth` ($\Theta_t > 0$, `IsPeriodic`, $C^\infty$ on $(0, \infty) \times \mathbb{R}^d$).
  2. `periodicHeatKernel_unit_mass_and_fourier` ($\int_{\mathbb{T}^d} \Theta_t = 1$ and cosine Fourier series on $\mathbb{Z}^d$).
  3. `periodicHeatKernel_solves_heat_eq` ($\partial_t \Theta_t = \Delta_x \Theta_t$ for $t > 0$).
  4. `periodicHeatKernel_eLpNorm_le` (all-time and $(0, T]$ $L^q(\mathbb{T}^d)$ bounds for $1 \le q \le \infty$).
  5. `periodicHeatKernel_fderiv_eLpNorm_le` (global $t > 0$ gradient $L^q(\mathbb{T}^d)$ bound for $1 \le q \le \infty$).
- **Unlocks:** All quantitative kernel inputs for Duhamel smoothing (`imphc0`, `imphc`, `teo:sec12`) and the mild Fokker–Planck contraction.

### Group P3 — Periodic Heat Semigroup and Duhamel's Formula (`PDEBase/Parabolic`, 5 results)
- **Proposed module:** `lean/PDEBase/Parabolic/Duhamel.lean`
- **New `Spec/` definitions:** None (`0`; periodic spatial convolution $\int_{\mathbb{T}^d} \Theta_t(x - \text{torusSection } d\, y)\,g(y)\,d\mu(y)$ or $\int_{\text{euclideanCell } d} \Theta_t(x - y)\,g(y)\,dy$ can be written directly in statements or via a transparent helper if desired, avoiding extra `Spec/` surface).
- **Dependencies:** Group P2 + Group P1 (`periodic_parabolic_uniqueness`) + `AnalysisBase.Domains.PeriodicConvolution.young_periodic` + `AnalysisBase.Lp.MinkowskiIntegralTop.eLpNorm_lintegral_le`.
- **Results (5):**
  1. `periodicHeatKernel_semigroup` (Chapman–Kolmogorov $\int_{\mathbb{T}^d} \Theta_s(x - y)\Theta_t(y - z)\,dy = \Theta_{s+t}(x - z)$ for $s, t > 0$, immediate from `periodicHeatKernel_unit_mass_and_fourier` + orthogonality of `UnitAddTorus.mFourier`).
  2. `periodicHeatSemigroup_lp_lq_and_grad_le` ($L^p(\mathbb{T}^d) \to L^q(\mathbb{T}^d)$ bound $C_{d,T} t^{-\frac{d}{2}(1/p - 1/q)}$ on $(0, T]$ and global gradient smoothing $\|D_x(e^{t\Delta} g)\|_{L^q(\mathbb{T}^d)} \le C_d t^{-\frac{1}{2} - \frac{d}{2}(1/p - 1/q)} \|g\|_{L^p(\mathbb{T}^d)}$ for $1 \le p \le q \le \infty$, via `young_periodic`).
  3. `periodicHeatSemigroup_tendsto_zero` (uniform convergence $e^{t\Delta} g \to g$ as $t \downarrow 0^+$ for continuous periodic $g$, and $L^p(\mathbb{T}^d)$ convergence for $1 \le p < \infty$, adapting Evans §2.3.1b Theorem 1(iii), pp. 47–48).
  4. `periodic_duhamel_classical_solution` (for periodic $g \in C^0(\mathbb{R}^d)$ and $f$ continuous on $[0, T] \times \mathbb{R}^d$ with $f(t, \cdot) \in C^2(\mathbb{R}^d)$ uniformly bounded on $[0, T]$, $u(t, x) = (e^{t\Delta} g)(x) + \int_0^t (e^{(t-s)\Delta} f(s))(x)\,ds$ solves $\partial_t u - \Delta u = f$ classically on $(0, T) \times \mathbb{R}^d$ with $u(0, \cdot) = g$; Evans §2.3.1c Theorem 2, pp. 49–51; uniqueness from Group P1 identifies *every* classical solution with its Duhamel formula, and $t \mapsto T - t$ gives the backward terminal-value representation).
  5. `periodic_duhamel_lp_linfty_and_grad_bounds` (the $L^p_x$ / $L^\infty_t L^p_x \to L^\infty_{t,x}$ and $W^{1,\infty}_x$ Duhamel convolution estimates when $p > d/2$, via `eLpNorm_lintegral_le` + $\int_0^t (t - s)^{-\alpha}\,ds = \frac{t^{1-\alpha}}{1-\alpha}$ for $\alpha < 1$).
- **Unlocks:** GPS `imphc0`, `imphc`, `imphc2`, `cor:cor2sec84`, `lhw`, `imphk`, and the parabolic bootstrap in `teo:sec12` / `teo1sec13`.

### Group P4 — Linear Fokker–Planck Solver with Smooth Drift and Smooth-Density Adjoint Representation (`PDEBase/Parabolic`, 5 results)
- **Proposed module:** `lean/PDEBase/Parabolic/FokkerPlanck.lean`
- **New `Spec/` definitions:** None (`0`).
- **Dependencies:** Groups P1, P2, P3 + Mathlib's `ContractingWith.exists_fixedPoint` + `AnalysisBase.Sobolev.CylinderGreen`.
- **Recommended solver strategy (Duhamel contraction on $C([0, T]; C^k(\mathbb{T}^d))$ vs Galerkin):**
  - *Why Duhamel fixed point beats Galerkin here:* Evans §7.1.2–7.1.3 (Theorems 1–7, pp. 376–388) constructs weak solutions in $L^2(0, T; H^1)$ with $\mathbf{u}' \in L^2(0, T; H^{-1})$, then differentiates the Galerkin ODE $m$ times in $t$ and invokes elliptic $H^{2m+2}$ regularity at each step to reach $C^\infty(\bar U_T)$ (Theorem 7, p. 388). Formalizing $H^{2m}(\mathbb{T}^d)$ elliptic regularity and Bochner time-differentiation is heavy and not yet in `AnalysisBase`.
  - *By contrast, on the translation-invariant torus $\mathbb{T}^d$*, integrating the drift term by parts gives the mild Fokker–Planck map
    $$(\mathcal{T}\rho)(t, x) := (e^{t\Delta}\rho_0)(x) + \int_0^t \int_{\text{euclideanCell } d} \nabla_x \Theta_{t-s}(x - y) \cdot \bigl(b(s, y)\,\rho(s, y)\bigr)\,dy\,ds + \int_0^t (e^{(t-s)\Delta} f(s))(x)\,ds.$$
    Because spatial derivatives commute with periodic convolution, $\partial_x^\alpha (\nabla_x \Theta_{t-s} * (b\rho)) = \nabla_x \Theta_{t-s} * \partial_y^\alpha(b\rho)$ **keeps the exact same integrable kernel $\nabla_x \Theta_{t-s}$ ($\|\nabla_x \Theta_\tau\|_{L^1(\mathbb{T}^d)} \le C_d \tau^{-1/2}$) at every $C^k_x$ order $k \ge 0$!** Under the exponentially weighted norm $\sup_{t \in [0, T]} e^{-\lambda t} \|\rho(t)\|_{C^k(\mathbb{T}^d)}$ for $\lambda$ large, $\mathcal{T}$ is a strict Banach contraction on $C([0, T]; C^k(\mathbb{T}^d))$ for every $k \in \mathbb{N}$. At $k = 3$, $\operatorname{div}_x(b\rho) + f \in C([0, T]; C^2(\mathbb{T}^d))$, so Group P3's `periodic_duhamel_classical_solution` upgrades the fixed point immediately to a classical solution, and iterating $k$ + PDE substitution $\partial_t \rho = \Delta\rho + \operatorname{div}(b\rho) + f$ yields full $C^\infty([0, T] \times \mathbb{T}^d)$ smoothness with **zero** Sobolev embedding or $H^{2m}$ elliptic regularity prerequisites!
- **Results (5):**
  1. `existsUnique_periodic_fokker_planck_mild` (contraction existence and uniqueness in $C([0, T]; C^k(\mathbb{T}^d))$ for every $k \in \mathbb{N}$ when $b, f, \rho_0$ are smooth and periodic).
  2. `existsUnique_periodic_fokker_planck_smooth` (classical solution $\rho \in C^\infty([0, T] \times \mathbb{R}^d)$ on $[0, T] \times \mathbb{T}^d$ solving $\partial_t \rho - \Delta \rho - \operatorname{div}_x(b\rho) = f$, $\rho(0, \cdot) = \rho_0$, unique by Group P1).
  3. `periodic_fokker_planck_mass_and_positivity` (for $f \equiv 0$, $\int_{\mathbb{T}^d} \rho(t, x)\,dx = \int_{\mathbb{T}^d} \rho_0(x)\,dx$ for all $t \in [0, T]$ by periodic divergence IBP, and $\rho_0 \ge \delta > 0 \implies \rho(t, x) \ge e^{-Mt}\delta > 0$ by Group P1).
  4. `periodic_adjoint_duality_smooth_density` (for any $\tau \in [0, T)$, classical backward solution $v$ of $-\partial_t v - \Delta v + b \cdot \nabla_x v = h$ on $[\tau, T] \times \mathbb{T}^d$, and forward Fokker–Planck solution $\rho$ on $[\tau, T] \times \mathbb{T}^d$ with smooth $\rho(\tau, \cdot) = \rho_0$, $\int_{\mathbb{T}^d} v(\tau)\rho_0 = \int_{\mathbb{T}^d} v(T)\rho(T) + \int_\tau^T \int_{\mathbb{T}^d} h\,\rho$).
  5. `exists_smooth_positive_dirac_family_torus` (using $\rho_0^\varepsilon(x) := \Theta_\varepsilon(x - x_0) > 0$ from Group P2: smooth, periodic, strictly positive, unit mass, with $\int_{\mathbb{T}^d} \varphi(x)\,\rho_0^\varepsilon(x)\,dx \to \varphi(x_0)$ as $\varepsilon \downarrow 0^+$ for every continuous periodic $\varphi$, cleanly replacing singular $\delta_{x_0}$ initial data!).
- **Unlocks:** All adjoint-method arguments in GPS (`ADJ2`, `cram11`, `cram12`, `pram1`, `uReg1` Steps 3–4, `ADJ1`, `ADJw`, `c8p`, `p8p3`) without measures or distribution-valued initial traces.

---

## 5. Imprecisions and Subtle Points in the Sources (Neutral Notes for the Owner)

1. **Large-time behavior of the periodic heat kernel $L^q(\mathbb{T}^d)$ bound (GPS 2016 `super-April2015.tex:952`; GPS 2015 `cpde_final.tex:1491`).**
   - Both papers write $\|\theta(\cdot, t)\|_{L^q(\mathbb{T}^d)} \le C t^{-\frac{d}{2}(1 - 1/q)}$ (written $C t^{-d/(2p)}$ with $1/p + 1/q = 1$) without explicitly noting that $C$ depends on the finite horizon $T$. On the compact torus $\mathbb{T}^d$ of unit measure, $\int_{\mathbb{T}^d} \Theta_t = 1$ and $\Theta_t > 0$ imply $\|\Theta_t\|_{L^q(\mathbb{T}^d)} \ge \|\Theta_t\|_{L^1(\mathbb{T}^d)} = 1$ for every $t > 0$ and $q \ge 1$, whereas $t^{-\frac{d}{2}(1 - 1/q)} \to 0$ as $t \to +\infty$ whenever $q > 1$ and $d \ge 1$.
   - *Resolution in Group P2:* `periodicHeatKernel_eLpNorm_le` states both the exact all-time bound $(1 + (4\pi t)^{-1/2})^{d(1 - 1/q)}$ for all $t > 0$ and the pure-power bound $C_{d,T} t^{-\frac{d}{2}(1 - 1/q)}$ restricted to $t \in (0, T]$ (`Ioc 0 T`). By contrast, for $\nabla_x \Theta_t$ the zero Fourier mode vanishes, so `periodicHeatKernel_fderiv_eLpNorm_le` holds globally for all $t > 0$ with $C$ depending only on $d$.

2. **Dirac initial condition $\rho(\cdot, \tau) = \delta_{x_0}$ in nonlinear power testing of the adjoint equation (GPS 2016 `super-April2015.tex:1053–1141`, Proposition `pram1` line 1102).**
   - Equation `ADJ2` (lines 1049–1053) initializes $\rho(x, \tau) = \delta_{x_0}$, asserts $\rho > 0$ (line 1057), and in the proof of Proposition `pram1` (line 1102) multiplies `ADJ2` by $\nu \rho^{\nu - 1}$ ($\nu \in (0, 1)$, so $\nu - 1 < 0$) and integrates over $[\tau, T] \times \mathbb{T}^d$, evaluating $\int_{\mathbb{T}^d} \rho^\nu(x, \tau)\,dx$ at the initial slice $t = \tau$ (lines 1105–1113, bounded by $(\int \rho(x, \tau)\,dx)^\nu = 1$ via Hölder/Jensen). For a literal Dirac measure $\delta_{x_0}$, $\delta_{x_0}^\nu$ is undefined at $t = \tau$ (its smooth approximations satisfy $\int (\rho_0^\varepsilon)^\nu \to 0$, which still satisfies $\le 1$ with the sign in line 1105: Look carefully at line 1105!).
   - *Sign check on `super-April2015.tex:1103–1113` (`pram1`):* Multiplying $\rho_t - \Delta\rho - \operatorname{div}(D_pH\,\rho) = 0$ by $\nu\rho^{\nu-1}$ gives
     $$\frac{d}{dt}\int_{\mathbb{T}^d} \rho^\nu\,dx + \nu(1 - \nu)\int_{\mathbb{T}^d} \rho^{\nu-2}|D\rho|^2\,dx - \nu(1 - \nu)\int_{\mathbb{T}^d} \rho^{\nu-1} D_pH \cdot D\rho\,dx = 0$$
     (note the **minus** sign on the $\nu(1 - \nu)$ drift term because $-\int \nu\rho^{\nu-1}\operatorname{div}(b\rho) = +\nu(\nu - 1)\int \rho^{\nu-1} b \cdot D\rho = -\nu(1 - \nu)\int \rho^{\nu-1} b \cdot D\rho$). Integrating on $[\tau, T]$ puts $\int_{\mathbb{T}^d} \rho^\nu(T) - \int_{\mathbb{T}^d} \rho^\nu(\tau)$ on the left, so moving $\int \rho^\nu(\tau)$ to the right bounds $\nu(1 - \nu)\int_\tau^T \int \rho^{\nu-2}|D\rho|^2$ by $\int_{\mathbb{T}^d} \rho^\nu(\tau) + C\int_\tau^T \int |D_pH|^2 \rho^\nu \le 1 + C\int_\tau^T \int |D_pH|^2$, because for any smooth probability density $\rho_0^\varepsilon > 0$, $\int (\rho_0^\varepsilon)^\nu \le (\int \rho_0^\varepsilon)^\nu = 1$! (Line 1103 in the TeX writes $+\nu(\nu-1)\int_\tau^T \int_{\mathbb{T}^d} \rho^{\nu-2}|D\rho|^2$ where $\nu - 1 < 0$ is a sign slip in the intermediate display, corrected implicitly by line 1108.) Working throughout with smooth positive $\rho_0^\varepsilon = \Theta_\varepsilon(\cdot - x_0)$ (Group P4, results 3–5) makes every step of `cram11`, `cram12`, `pram1`, and `uReg1` classical and uniform in $\varepsilon > 0$, passing to $\varepsilon \downarrow 0^+$ only in the final linear pairing $\int u(\cdot, \tau)\rho_0^\varepsilon \to u(x_0, \tau)$.

3. **Exponent borderline $p > d/2$ vs $p \ge d/2$ in `imphc0` (GPS 2016 `super-April2015.tex:462, 956–966`; GPS 2015 `cpde_final.tex:1456, 1502–1514`).**
   - Both papers state `imphc0` under the strict inequality $p > d/2$ (`super-April2015.tex:462`, `cpde_final.tex:1456`), so that $-\frac{d}{2p} > -1$ makes $t \mapsto t^{-d/(2p)}$ integrable on $(0, T - \tau)$. In dimension $d = 1$, $p \ge 1 > 1/2$ is automatic; in $d \ge 2$, $p > d/2$ forces $p > 1$, so the conjugate exponent $q$ satisfies $1 \le q < \infty$. Formalizing `periodic_duhamel_lp_linfty_and_grad_bounds` with explicit hypotheses `1 ≤ p` and `(d : ℝ) / 2 < p` (for $L^\infty$ bounds) and `(d : ℝ) < p` (so $\frac{1}{2} + \frac{d}{2p} < 1$, for $W^{1,\infty}$ gradient Duhamel bounds) avoids any implicit division or integrability gap.

4. **Space-time regularity required for Duhamel's classical solution (Evans §2.3.1c Theorem 2, pp. 49–51).**
   - Evans §2.3.1c assumes $f \in C^2_1(\mathbb{R}^n \times [0, \infty))$ with compact support (`p. 49–50`), differentiating $f$ in both $t$ and $x^2$ inside the integral. For the mild-to-classical Fokker–Planck upgrade in Group P4, differentiating $f(s, y) = \operatorname{div}_y(b(s, y)\rho(s, y))$ with respect to $s$ before $\partial_t \rho$ is known to exist would be circular!
   - *Standard resolution in Group P3 (`periodic_duhamel_classical_solution`):* On $\mathbb{T}^d$, spatial smoothness $f \in C^0([0, T]; C^2(\mathbb{T}^d))$ alone (with **no** $\partial_t f$ hypothesis!) suffices to differentiate $u(t, x) = \int_0^t (e^{(t-s)\Delta} f(s))(x)\,ds$: write $\Delta_x (e^{(t-s)\Delta} f(s)) = e^{(t-s)\Delta} (\Delta_x f(s))$, which is continuous and bounded up to $s = t$ when $f \in C^0_t C^2_x$, so $\partial_t (e^{(t-s)\Delta} f(s)) = \Delta_x (e^{(t-s)\Delta} f(s))$ is bounded and continuous on $\{0 \le s < t \le T\}$ and fundamental-theorem/Leibniz differentiation in $t$ works without $\partial_t f$.

5. **Boundary compatibility conditions in Evans §7.1.3 Theorems 6–7 (pp. 386–388).**
   - Evans's higher regularity theorems on bounded open sets $U \subset \mathbb{R}^n$ require $m$-th order trace compatibility conditions ($g_0 \in H^1_0(U), g_1 = f(0) - Lg_0 \in H^1_0(U), \dots$) at $\partial U \times \{t = 0\}$. On $\mathbb{T}^d$ there is no spatial boundary, so smooth periodic data $\rho_0 \in C^\infty(\mathbb{T}^d)$, $b, f \in C^\infty([0, T] \times \mathbb{T}^d)$ satisfy smoothness up to $t = 0$ unconditionally.
