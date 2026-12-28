# Distributions and Test Functions Plan: Torus, Cylinder, and Open Sets of $\mathbb{R}^d$

**Date:** 5 November 2026  
**Task:** `DISTRIBUTIONS-PLAN`  
**Branch:** `work/DISTRIBUTIONS-PLAN`  
**Toolchain:** Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`

This document plans how weak derivatives, Sobolev spaces, bounded variation, and weak PDE/MFG formulations on the torus $\mathbb{T}^d$, the space-time cylinder $(0,T) \times \mathbb{T}^d$, and open sets $\Omega \subseteq \mathbb{R}^d$ connect to Mathlib's distribution and test-function API (`TestFunction`, `ContDiffMapSupportedIn`, `Distribution`, `TemperedDistribution`, `LineDeriv`, `AEEqOfIntegralContDiff`). It compares that API with the project's approved definitions (`lean/AnalysisBase/Domains/TorusWeakDerivative.lean` and decisions D1–D4 in `pending_decisions.md`) without proposing to alter any approved definition.

---

## 1. What the Papers Need

Each target paper in `paper_registry/ROADMAP.md` and `paper_registry/analysis/` uses test functions, weak derivatives, and distributional formulations in one of three geometric settings:

### 1.1 Stationary First-Order MFG on $\mathbb{T}^d$ — Ferreira–Gomes–Üçer (2025)
- **Weak partial derivatives and $W^{1,p}(\mathbb{T}^d)$** (`paper_registry/analysis/FerreiraGomesUcer2025.md:46–53`):
  - Smooth $\mathbb{Z}^d$-periodic test functions $\varphi \in C^\infty_{\mathrm{per}}(\mathbb{T}^d)$ with $\int_{\mathbb{T}^d} \partial_i \varphi = 0$ (line 46).
  - Weak partial derivative $\int_{\mathbb{T}^d} g\,\varphi = -\int_{\mathbb{T}^d} f\,\partial_i \varphi$, uniqueness of weak derivatives via compactly supported smooth bumps inside the fundamental cell, and closure under weak limits in $L^p(\mathbb{T}^d)$ (lines 49–51).
  - Density of smooth periodic functions in $W^{1,p}(\mathbb{T}^d)$ for $1 \le p < \infty$ via periodic convolution with smooth bump kernels (lines 48, 52).
- **Strong and weak solution concepts** (`paper_registry/analysis/FerreiraGomesUcer2025.md:11–18, 64–67, 138–143`):
  - Strong transport equation `def:transport-strong`: $m \in L^{\bar\beta}(\mathbb{T}^d)$, flux $J(x, Du, m) \in L^1(\mathbb{T}^d; \mathbb{R}^d)$, tested against all $\varphi \in C^\infty_{\mathrm{per}}(\mathbb{T}^d)$ via $\int_{\mathbb{T}^d} ((m - 1)\varphi + J \cdot D\varphi) = 0$ (`lean/Papers/FerreiraGomesUcer2025/Spec/Solutions.lean:51–59`).
  - Extension of weak integral identities from smooth periodic tests $\varphi \in C^\infty_{\mathrm{per}}(\mathbb{T}^d)$ to Sobolev test functions $w \in W^{1,\bar\gamma}(\mathbb{T}^d)$ by smooth density (`FerreiraGomesUcer2025.md:64`).
  - Weak variational inequality `def:weak-solution-concept`: tested against pairs $(\mu, \upsilon) \in L^\infty(\mathbb{T}^d) \times W^{1,\infty}(\mathbb{T}^d)$ with $\operatorname*{ess\,inf} \mu > 0$ (`FerreiraGomesUcer2025.md:17, 138–139`).

### 1.2 Stationary and Time-Dependent Second-Order MFG on $\mathbb{T}^d$ and $(0,T) \times \mathbb{T}^d$
- **Representative MFG target and Weak-Strong Uniqueness (Ferreira–Gomes–Majrashi 2025)** (`plan.md:1004–1012`, `paper_registry/ROADMAP.md:27–38`):
  - Stationary weak Fokker–Planck equation on $\mathbb{T}^d$: $\int_{\mathbb{T}^d} m\,(-\nu \Delta \varphi + D_p H(x, Du) \cdot D\varphi)\,dx = 0$ for all $\varphi \in C^2(\mathbb{T}^d)$ (`plan.md:1006`).
  - Distributional second-order HJB and Fokker–Planck equations in $\mathcal{D}'(\mathbb{T}^d)$ and on $(0,T) \times \mathbb{T}^d$ tested against smooth periodic functions (`WeakStrongMFG/Stationary/Defs.lean:53–91`, `WeakStrongMFG/TimeDependent/Defs.lean:160–245`).
- **Gomes–Pimentel–Sánchez-Morgado (2015, 2016)** (`paper_registry/analysis/GomesPimentelSanchezMorgado2015-2016.md:118–135`):
  - Smooth periodic functions on $\mathbb{T}^d$ and $\mathbb{T}^d \times [0,T]$, periodic integration by parts $\int_{\mathbb{T}^d} \partial_i f\,g = -\int_{\mathbb{T}^d} f\,\partial_i g$ and $\int_{\mathbb{T}^d} f\,\Delta g = -\int_{\mathbb{T}^d} Df \cdot Dg$ (lines 118–120).
  - Adjoint Fokker–Planck equations `ADJ1`, `ADJ2`, `ADJw` where terminal Dirac $\delta$ data can be replaced by smooth positive mass-$1$ mollifiers (lines 55, 86, 133).
- **Ferreira–Gomes–Tada (2021)** (`paper_registry/analysis/TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md:114–155`):
  - High-order weak derivatives on the cylinder $\Omega_T = (0,T) \times \mathbb{T}^d$ for $H^{2k}(\Omega_T)$ and spatial weak gradient in $L^\gamma(0,T; W^{1,\gamma}(\mathbb{T}^d))$ (lines 136–143).

### 1.3 Time-Dependent First-Order MFG on $(0,T) \times \mathbb{T}^d$ — Gomes–Üçer (2026)
- **Space-time cylinder tests and weak derivatives** (`paper_registry/analysis/TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md:18–25, 51–88`, `paper_registry/analysis/GomesUcer2026-graph.md:24–31, 131, 179–226`):
  - Test class $C^1(\overline{Q})$ periodic in $x$ on $Q = (0,T) \times \mathbb{T}^d$, including tests vanishing at $t = T$, $t = 0$, or both (`TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md:61`, `GomesUcer2026-graph.md:27`).
  - Isotropic Sobolev space $W^{1,\gamma}(Q)$ and terminal-zero subspace $W^{1,\gamma}_T(Q)$ for the regularized problem (`TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md:52, 62–63`, `GomesUcer2026-graph.md:131`).
  - Anisotropic $BV(Q)$ at the limit level: $u \in BV(Q)$ with spatial weak gradient $Du \in L^\alpha(Q; \mathbb{R}^d)$ and time derivative $u_t$ a finite signed Radon measure on $Q$ decomposed as $du_t = u_t^{\mathrm{ac}}\,dt\,dx + du_t^s$ (`TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md:53, 69–73`, `GomesUcer2026-graph.md:24–31, 179, 186`).
  - Distributional Hamilton–Jacobi inequality $-u_t + H(t,x,Du,m) \le 0$ in the sense of measures/distributions on $Q$ (`def:hjb-strong`, `GomesUcer2026-graph.md:26, 224`), and weak transport equation `def:transport-strong` against $\varphi \in C^1(\overline{Q})$ with $\varphi(T,\cdot) = 0$ (`GomesUcer2026-graph.md:27`).
  - Three-stage test-function enlargement in `weak.is.strong` (`lem:mu-improved`, `lem:upsilon-improved`, `full-test-functions`, `GomesUcer2026-graph.md:180–226`): from continuous/smooth tests to bounded Borel densities and $BV$ value tests via one-sided space-time mollification (`TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md:77–78, 106`).

### 1.4 Variational First-Order MFG on Open Euclidean Cylinders $(0,T) \times \Omega$ — Gomes–Ricciardi (2026)
- **Euclidean open domains, $BV$, and distributional subsolutions** (`paper_registry/analysis/GomesRicciardi2026-graph.md:66, 94–134, 212–280`):
  - Open bounded domain $\Omega \subset \mathbb{R}^d$ with smooth/Lipschitz boundary and space-time cylinder $Q = (0,T) \times \Omega$.
  - Weak transport identity with boundary inflow tested against terminal-zero $C^1(\overline{Q})$ and $W^{1,\infty}(Q)$ test functions (`either` line 66, `solitem3` line 97, `pro33` line 110, `gap:slice-tests` lines 256, 474).
  - Distributional Hamilton–Jacobi subsolution inequality `-u_t + H(x, Du) \le 0` tested against nonnegative $\varphi \in C^\infty_c((0,T) \times \Omega)$ or boundary-touching tests at $t = T$ (`solitem1` line 95, `eq:distribution` line 127, `eq:local` line 128, `eq:distrib` line 134, `gap:affine-tests` lines 259, 477).
  - Bounded variation $BV((0,T) \times \Omega)$ tested against $C^1_c((0,T) \times \Omega; \mathbb{R}^{d+1})$ vector fields (`defmfg` line 94, `u:compact-limit` line 226).

---

## 2. What Mathlib, `lean/`, and the Read-Only Siblings Already Have

### 2.1 Mathlib (`v4.35.0`, `.lake/packages/mathlib/Mathlib/Analysis/Distribution/`)

Mathlib v4.35.0 contains a new distribution and test-function library in `Mathlib/Analysis/Distribution/`:

1. **Test functions on open sets of a normed space** (`Mathlib/Analysis/Distribution/TestFunction.lean`, `ContDiffMapSupportedIn.lean`):
   - `ContDiffMapSupportedIn E F n K` (notation `𝓓^{n}_{K}(E, F)` and `𝓓_{K}(E, F)` for `n = ⊤`): bundled $C^n$ maps `E → F` with `tsupport f ⊆ K` for `K : Compacts E`, equipped with the Fréchet seminorm topology (`ContDiffMapSupportedIn.topologicalSpace`).
   - `TestFunction Ω F n` (scoped notation `𝓓^{n}(Ω, F)` and `𝓓(Ω, F)` for `n = ⊤` in scope `Distributions`, lines 67–80): bundled functions `toFun : E → F` on a real normed space `E` for an open set `Ω : TopologicalSpace.Opens E` and regularity `n : ℕ∞`, carrying:
     - `TestFunction.contDiff : ContDiff ℝ n f` (line 127),
     - `TestFunction.hasCompactSupport : HasCompactSupport f` (line 128),
     - `TestFunction.tsupport_subset : tsupport f ⊆ Ω` (line 130),
     - `TestFunction.zero_on_compl : EqOn f 0 Ωᶜ` (line 131).
   - LF topology and universal property: `TestFunction.topologicalSpace` (line 274), `TestFunction.ofSupportedIn` / `TestFunction.ofSupportedInCLM` (lines 243, 319), `TestFunction.continuous_iff_continuous_comp` (line 335), `TestFunction.mkCLM` (line 353), `TestFunction.limitCLM` (line 370).
   - Continuous linear operations on `𝓓^{n}(Ω, F)`:
     - Inclusion across regularity and open sets: `TestFunction.monoCLM : 𝓓^{n₁}(Ω₁, F) →L[𝕜] 𝓓^{n₂}(Ω₂, F)` when `n₂ ≤ n₁ ∧ Ω₁ ≤ Ω₂` (line 469).
     - Fréchet derivative: `TestFunction.fderivCLM 𝕜 n k : 𝓓^{n}(Ω, F) →L[𝕜] 𝓓^{k}(Ω, E →L[ℝ] F)` for `k + 1 ≤ n` (line 508).
     - Directional derivative: `TestFunction.lineDerivCLM 𝕜 v : 𝓓^{n}(Ω, F) →L[𝕜] 𝓓^{k}(Ω, F)` (line 562), with `LineDeriv E 𝓓(Ω, F) 𝓓(Ω, F)` instance `∂_{v} f` (`TestFunction.lineDerivOp_eq_lineDerivCLM`, line 620).
     - Multiplication by $C^n$ functions: `TestFunction.bilinLeftCLM` (line 762).
     - Integration against locally integrable functions: `TestFunction.integrable_bilin` (line 666), `TestFunction.integrable_smul` (line 677), `TestFunction.integralAgainstBilinCLM` (line 707).

2. **Distributions on open sets** (`Mathlib/Analysis/Distribution/Distribution.lean`):
   - `Distribution Ω F n` (scoped notation `𝓓'^{n}(Ω, F)` and `𝓓'(Ω, F)` for `n = ⊤`, lines 166–175): defined as `abbrev Distribution := 𝓓^{n}(Ω, ℝ) →L_c[ℝ] F` (continuous linear maps with the compact convergence topology).
   - `Distribution.mapCLM` (line 189): postcomposition with `A : F →L[ℝ] F'`.
   - `Distribution.delta` (line 202): Dirac delta distribution `delta x : 𝓓'^{n}(Ω, ℝ)` with `Distribution.delta_apply` and `Distribution.delta_eq_zero_of_notMem`.
   - `Distribution.lineDerivCLM` (line 235): distributional directional derivative `𝓓'^{k}(Ω, F) →L[ℝ] 𝓓'^{n}(Ω, F)` defined by `- (TestFunction.lineDerivCLM ℝ v).precompCompactConvergenceCLM _`, with `LineDeriv E 𝓓'(Ω, F) 𝓓'(Ω, F)` instance satisfying `Distribution.lineDerivOp_apply_apply : ∂_{m} f g = f (- ∂_{m} g)` (line 269).
   -Locally integrable functions as distributions (`Distribution.ofFun`, lines 303–388):
     - `Distribution.ofFun Ω f μ n : 𝓓'^{n}(Ω, F)` sending `φ` to `∫ x, φ x • f x ∂μ` when `LocallyIntegrableOn f Ω μ` (`Distribution.ofFun_apply`, line 307) and `0` otherwise (`Distribution.ofFun_eq_zero`, line 312).
     - Algebraic and congruence lemmas: `Distribution.ofFun_zero` (line 323), `Distribution.ofFun_congr_ae` (line 327), `Distribution.ofFun_add` (line 341), `Distribution.ofFun_neg` (line 351), `Distribution.ofFun_smul` (line 358), `Distribution.ofFun_dirac_eq_delta` (line 367).
     - **Fundamental lemma of the calculus of variations (`Distribution.ofFun_injective`, line 373)**: if `LocallyIntegrableOn f Ω μ`, `LocallyIntegrableOn f' Ω μ`, and `ofFun Ω f μ n = ofFun Ω f' μ n`, then `f =ᵐ[μ.restrict Ω] f'`.

3. **Distributional derivative and Laplacian notation classes** (`Mathlib/Analysis/Distribution/DerivNotation.lean`):
   - `LineDeriv V E F` (notation `∂_{v}`), `LineDeriv.iteratedLineDerivOp` (notation `∂^{m}`), `LineDerivAdd`, `LineDerivSMul`, `LineDerivLeftSMul`, `ContinuousLineDeriv`, `LineDeriv.lineDerivOpCLM` (lines 35–186).
   - `Laplacian E F` (notation `Δ`) and `LineDeriv.laplacianCLM` ($\sum_i \partial_{e_i} \partial_{e_i}$ over an orthonormal basis, lines 264–356).

4. **Support of distributions and fundamental lemma on manifolds/normed spaces** (`Mathlib/Analysis/Distribution/Support.lean`, `AEEqOfIntegralContDiff.lean`):
   - `Distribution.IsVanishingOn`, `Distribution.dsupport`, `Distribution.dsupport_lineDerivOp_subset`, `Distribution.dsupport_delta` (`Support.lean:59–330`).
   - `ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `ae_eq_of_integral_contDiff_smul_eq`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` (`AEEqOfIntegralContDiff.lean:185–211`), plus manifold versions `ae_eq_zero_of_integral_contMDiff_smul_eq_zero` (line 44).

5. **Tempered distributions and Fourier/Bessel-potential Sobolev spaces** (`Mathlib/Analysis/Distribution/TemperedDistribution.lean`, `FourierMultiplier.lean`, `Sobolev.lean`, `Mathlib/Analysis/FunctionalSpaces/BesselPotentialSpace.lean`):
   - `TemperedDistribution E F` (notation `𝓢'(E, F)`): defined as `𝓢(E, ℂ) →Lₚₜ[ℂ] F` over **complex** vector spaces `[Module ℂ F]` (`TemperedDistribution.lean:53`).
   - Embeddings `MeasureTheory.Measure.toTemperedDistribution`, `SchwartzMap.toTemperedDistributionCLM`, `MeasureTheory.Lp.toTemperedDistributionCLM`, and `MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot` (`TemperedDistribution.lean:79–228`).
   - `TemperedDistribution.MemSobolev s p f` and `BesselPotentialSpace`: defined on the whole space `E` for complex-valued `F` (`[NormedSpace ℂ F]`) via the Fourier multiplier `(1 + ‖x‖^2)^(s/2)` (`Sobolev.lean:73, 153`).

### 2.2 This Project's `lean/`

1. **Hybrid torus model and weak derivatives** (`lean/AnalysisBase/Spec/Domains/Torus.lean`, `lean/AnalysisBase/Domains/TorusModel.lean`, `lean/AnalysisBase/Domains/TorusWeakDerivative.lean`):
   - Approved in Decision D1 (`pending_decisions.md`): `torusMeasure d`, `IsPeriodic`, `partialDeriv`, `Cell d`, `cellEquiv d`, `euclideanCell d`, `torusQuotient d`, `torusSection d`, `SmoothPeriodic d`, `SmoothPeriodic.toTorus`, `SmoothPeriodic.derivToTorus`, and `HasWeakDeriv`.
   - `TorusWeakDerivative.lean` also provides `HasWeakDerivLp`, `TorusBump.periodicTest` (periodizing any $C^\infty$ compactly supported bump inside $(0,1)^d$ to `SmoothPeriodic d`, line 435), `TorusBump.ae_eq_of_integral_smoothPeriodic_eq` (using Mathlib's `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, line 448), `HasWeakDeriv.unique` (line 491), `HasWeakDeriv.of_smoothPeriodic` (line 206), and `HasWeakDeriv.smul_smooth` (line 240).
2. **Torus Sobolev space $W^{1,p}(\mathbb{T}^d)$** (`lean/AnalysisBase/Spec/Sobolev/Torus.lean`, `lean/AnalysisBase/Sobolev/Torus.lean`, `TorusDensity.lean`, `TorusLattice.lean`, `TorusPoincare.lean`):
   - Approved in Decision D2 (`pending_decisions.md`): `Ambient d p`, `weakGradientGraph d p`, `W1p d p`, `value`, `gradient`, defined via `lpPairing` against `SmoothPeriodic d`.
3. **Cylinder Sobolev space $W^{1,p}((0,T) \times \mathbb{T}^d)$** (`lean/AnalysisBase/Spec/Sobolev/Cylinder.lean`, `lean/AnalysisBase/Sobolev/Cylinder.lean`, `CylinderGreen.lean`, `CylinderRepresentative.lean`, `CylinderTrace.lean`, `CylinderTraceTheorem.lean`):
   - Approved in Decision D3 (`pending_decisions.md`): `cylinderMeasure d T`, `CylinderLp d T p`, `C1PeriodicTest d`, `HasWeakTimeDeriv`, `HasWeakSpaceDeriv`, `Jet d T p`, `weakGraph d T p`, `SobolevGraph d T p`.
4. **Bounded variation on open Euclidean sets $\Omega \subseteq \mathbb{R}^d$** (`lean/AnalysisBase/Spec/BoundedVariation/Basic.lean` on `main`):
   - Approved in Decision D4 (`pending_decisions.md`): `E d := EuclideanSpace ℝ (Fin d)`, `coordDeriv`, `div`, `ScalarTest d Ω`, `UnitField d Ω`, `variation Ω u`, `MemBV Ω u`, `HasBVGradient Ω u D`.

### 2.3 Read-Only Siblings and Pinned External Sources

1. **`EllipticPDE` (`~/WorkLocal/lean4mfg/external/EllipticPDE-0ccb4cf/lean/EllipticPdes/Sobolev/`)**:
   - Already imports and builds directly on Mathlib's `TestFunction` and `Distribution`:
   - `EllipticPdes.HasWeakLineDerivOn Ω v u g μ` (`EllipticPdes/Sobolev/WeakDeriv.lean:59`): defined for `Ω : Opens E` as `LocallyIntegrableOn u Ω μ ∧ LocallyIntegrableOn g Ω μ ∧ ∂_{v} (Distribution.ofFun Ω u μ ⊤) = Distribution.ofFun Ω g μ ⊤`.
   - `EllipticPdes.HasWeakFDerivOn Ω u G μ` (`WeakDeriv.lean:66`): `∀ v, HasWeakLineDerivOn Ω v u (fun x => G x v) μ`.
   - `EllipticPdes.hasWeakLineDerivOn_iff` (`WeakDeriv.lean:84`): equivalence with integration by parts against compactly supported smooth functions.
   - `EllipticPdes.HasWeakLineDerivOn.ae_eq` (`WeakDeriv.lean:133`): 3-line proof of uniqueness via `Distribution.ofFun_injective`.
   - `EllipticPdes.IsTestFn Ω φ`, `EllipticPdes.IsTestFn.toTestFunction`, `EllipticPdes.isTestFn_iff_testFunction` (`EllipticPdes/Sobolev/Basic.lean:171, 321, 333`), and `EllipticPdes.mem_testFunctions_iff_testFunction` (`EllipticPdes/Sobolev/Graph.lean:195`), bridging bare-function test predicates to `𝓓(⟨Ω, hΩ⟩, ℝ)`.
   - Higher-order weak derivatives `EllipticPdes.HasIteratedWeakDerivOn` (`EllipticPdes/Regularity/HigherWeakDeriv.lean`) and negative-norm dual functionals `H⁻¹(Ω) = StrongDual ℝ (H1Graph.H01 μ Ω)` (`EllipticPdes/Form/Hneg.lean`).
2. **`DeGiorgi` (`~/WorkLocal/lean4mfg/external/DeGiorgi-4c1b307/DeGiorgi/`)**:
   - `DeGiorgi.HasWeakPartialDeriv i g f Ω`, `DeGiorgi.HasWeakGrad G f Ω`, `DeGiorgi.HasWeakDiv g F Ω` (`DeGiorgi/SobolevSpace/WeakDerivatives.lean:30–53`), tested against unbundled `φ : E → ℝ` with `ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω`; uniqueness `DeGiorgi.HasWeakPartialDeriv.ae_eq` (line 57) uses `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`.
   - `DeGiorgi.MemW1p`, `DeGiorgi.MemW1pWitness`, `DeGiorgi.MemW01p` (`DeGiorgi/SobolevSpace/Witnesses.lean:22–60`) and `DeGiorgi.IsSmoothTestOn` (`DeGiorgi/WeakFormulation/SmoothTests.lean:24`).
3. **`StationaryMFG` (`<sibling folders>/stationary MFG/StationaryMFG/Periodic/`)**:
   - `StationaryMFG.Periodic.SmoothPeriodic d` (`TestFunctions.lean`), `StationaryMFG.Periodic.HasWeakDerivPer` (`WeakDerivative.lean`), `StationaryMFG.Periodic.MemSobolevPer` (`Sobolev.lean`) on `Fin d → ℝ`, already superseded in `Lean4MFG` by the hybrid Euclidean torus model (`AnalysisBase/Spec/Domains/Torus.lean`, `AnalysisBase/Spec/Sobolev/Torus.lean`).
4. **`WeakStrongUniqueness` (`<sibling folders>/WeakStrongUniqueness/WeakStrongMFG/`)**:
   - `WeakStrongMFG.Stationary.IsStrongSolution_S` (`Stationary/Defs.lean:74`) and `WeakStrongMFG.TimeDependent.IsStrongSolution_T` (`TimeDependent/Defs.lean:215`), testing second-order HJB and Fokker–Planck equations against `SmoothPeriodic d` and `SmoothPeriodicST`.

---

## 3. Comparison with Adopted Definitions: Would Switching Help?

**Short answer:**
- **On the torus $\mathbb{T}^d$ and cylinder $(0,T) \times \mathbb{T}^d$ (Decisions D1, D2, D3): Switching to Mathlib's `TestFunction`, `Distribution`, or `TemperedDistribution` would NOT help and should NOT be done.** Keep the approved D1–D3 definitions and add thin bridge lemmas connecting `𝓓(openUnitCubeOpens d, ℝ)` to `SmoothPeriodic d` and `HasWeakDeriv`.
- **On open sets $\Omega \subseteq \mathbb{R}^d$ (including Decision D4 for $BV(\Omega)$ and Euclidean Sobolev spaces from `EllipticPDE`): Connecting directly to Mathlib's `TestFunction` (`𝓓^{n}(Ω, F)`) and `Distribution.ofFun` / `∂_{v}` DOES help substantially,** while leaving all approved definitions (including D4) unchanged.

### 3.1 Why Switching on the Torus and Cylinder Would Not Help

| Criterion | Approved Hybrid Model (`SmoothPeriodic d`, `HasWeakDeriv`, `C1PeriodicTest d`, D1–D3) | Mathlib `TestFunction` / `Distribution` (`𝓓^{n}(Ω, F)`, `𝓓'^{n}(Ω, F)`) | Mathlib `TemperedDistribution` / `MemSobolev` (`𝓢'(E, F)`) |
|---|---|---|---|
| **Carrier type** | `UnitAddTorus (Fin d)` for $L^p$; `EuclideanSpace ℝ (Fin d)` for periodic calculus | Requires `Ω : Opens E` in a normed vector space `[NormedSpace ℝ E]` (`UnitAddTorus` is not a normed space) | Whole normed space `E` only; no periodic or bounded domains |
| **Test functions** | Global $\mathbb{Z}^d$-periodic $C^\infty$ (or cylinder $C^1$) functions; no boundary vanishing at cell seams | Compact support inside `Ω` (`tsupport φ ⊆ Ω`); vanishes near $\partial(0,1)^d$ | Rapidly decaying Schwartz functions `𝓢(E, ℂ)`; nonzero periodic functions are not Schwartz |
| **Seam/boundary behaviour** | Periodic integration by parts has **zero boundary term** across the seam of `(0,1]^d`, which is essential for $\int_{\mathbb{T}^d} \partial_i \varphi = 0$, Poincaré–Wirtinger, difference quotients, and periodic mollification | Testing only on `𝓓((0,1)^d, ℝ)` forgets periodicity across the boundary of the cube: e.g. $f(x) = x_1$ on $(0,1)^d$ has weak derivative $1$ on $(0,1)^d$ in `𝓓'((0,1)^d, ℝ)` but is **not** in $W^{1,p}(\mathbb{T}^d)$ because of the jump across $x_1 = 0 \equiv 1$ | Cannot express period-1 seam conditions or cylinder time-face traces $t = 0, T$ |
| **Scalar field & exponents** | Real scalars `ℝ`, all $1 \le p \le \infty$, closed graph in native `Lp` | Real test functions `𝓓^{n}(Ω, ℝ)` into `F`; no built-in $W^{1,p}(\Omega)$ space | Complex scalars `[NormedSpace ℂ F]` required (`Sobolev.lean:65`); $L^2$-Fourier multiplier focus |

Notice the mathematical difference on the torus:
- If one replaced `SmoothPeriodic d` in `HasWeakDeriv` by `𝓓(openUnitCubeOpens d, ℝ)` (functions compactly supported strictly inside $(0,1)^d$), then a sawtooth function $f(x) = x_i$ on $(0,1]^d$ would have weak derivative $1$, violating periodic integration by parts $\int_{\mathbb{T}^d} \partial_i f = 0$ and breaking `HasWeakDeriv` under torus translations!
- Instead, the approved `HasWeakDeriv` tests against all `SmoothPeriodic d` functions (which encodes both interior weak differentiability *and* periodic boundary matching across the cell faces), while `TorusBump.periodicTest` embeds `𝓓(openUnitCubeOpens d, ℝ)` into `SmoothPeriodic d` whenever interior localization is needed (as `TorusWeakDerivative.lean:448–511` already does to prove `HasWeakDeriv.unique` from Mathlib's `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`).

### 3.2 Where Connecting to Mathlib's Distribution API Does Help

1. **Open-cube distributional bridge for the torus (`AnalysisBase/Domains`)**:
   - Every test function `φ : 𝓓(openUnitCubeOpens d, ℝ)` periodizes via `TorusBump.periodicTest` to `SmoothPeriodic d`.
   - Consequently, if $f, g : \mathbb{T}^d \to \mathbb{R}$ satisfy `HasWeakDeriv i f g`, then their Euclidean lifts $f \circ \mathrm{torusQuotient}, g \circ \mathrm{torusQuotient}$ satisfy the Mathlib distributional derivative equation
     $$\partial_{e_i}\bigl(\mathrm{Distribution.ofFun}\; (0,1)^d\; (f \circ q)\; \mathrm{volume}\; \top\bigr) = \mathrm{Distribution.ofFun}\; (0,1)^d\; (g \circ q)\; \mathrm{volume}\; \top$$
     in `𝓓'(openUnitCubeOpens d, ℝ)`. This makes every local interior theorem on open subsets of $\mathbb{R}^d$ immediately applicable to torus Sobolev functions on $(0,1)^d$ (and on any translated open cube).
2. **Euclidean weak derivatives and Sobolev spaces on open $\Omega \subseteq \mathbb{R}^d$ (`AnalysisBase/Sobolev`, `PDEBase/Elliptic`)**:
   - On open $\Omega \subseteq \mathbb{R}^d$, Mathlib's `𝓓(⟨Ω, hΩ⟩, ℝ)`, `Distribution.ofFun`, `Distribution.ofFun_injective`, and `LineDeriv` (`∂_{v}`) are already used by `EllipticPDE` (`EllipticPdes.HasWeakLineDerivOn` and `EllipticPdes.HasWeakFDerivOn` in `EllipticPdes/Sobolev/WeakDeriv.lean`).
   - Adopting or interfacing with `EllipticPdes.HasWeakLineDerivOn` / `HasWeakFDerivOn` (specialized to `EuclideanSpace ℝ (Fin d)`) gives a direct connection to Mathlib's `Distribution` API, with 1-line uniqueness (`Distribution.ofFun_injective`) and linearity (`Distribution.ofFun_add`, `LineDeriv.lineDerivOp_add`).
3. **Bounded variation $BV(\Omega)$ on open $\Omega \subseteq \mathbb{R}^d$ (`AnalysisBase/BoundedVariation`)**:
   - Decision D4 (`lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`) defines `ScalarTest d Ω` with fields `(val, regular : ContDiff ℝ 1 val, compact : HasCompactSupport val, inside : tsupport val ⊆ Ω)`.
   - For `hΩ : IsOpen Ω`, `ScalarTest d Ω` is definitionally isomorphic to Mathlib's `𝓓^{1}(⟨Ω, hΩ⟩, ℝ)` (`TestFunction ⟨Ω, hΩ⟩ ℝ 1`), and `UnitField d Ω` is the unit-ball subtype `{φ : 𝓓^{1}(⟨Ω, hΩ⟩, E d) // ∀ x, ‖φ x‖ ≤ 1}`.
   - Without changing Decision D4, a two-line equivalence `ScalarTest d Ω ≃ 𝓓^{1}(⟨Ω, hΩ⟩, ℝ)` lets `BoundedVariation` use Mathlib's `TestFunction.monoCLM ℝ : 𝓓(⟨Ω, hΩ⟩, F) →L[ℝ] 𝓓^{1}(⟨Ω, hΩ⟩, F)` ($C^\infty_c(\Omega) \hookrightarrow C^1_c(\Omega)$), `TestFunction.integrable_smul`, and `Distribution.ofFun_injective` when proving the deferred $C^\infty_c$ test equivalence noted in D4.

---

## 4. Proposed Exact Lean 4 Statements for the First Deliverable Group

The first useful deliverable group (**Group D1**, chapter `AnalysisBase/Domains` in `book/structure.toml`) bridges Mathlib's `TestFunction` (`𝓓(Ω, ℝ)`), `Distribution.ofFun`, and `LineDeriv` (`∂_{v}`) with the project's adopted `partialDeriv`, `SmoothPeriodic d`, `TorusBump.periodicTest`, and `HasWeakDeriv`.

- **No new `Spec/` definitions are required** for Group D1: `openUnitCubeOpens` and `smoothPeriodicOfOpenCubeTest` are transparent `abbrev`s unfolding to Mathlib's `TopologicalSpace.Opens` and the existing `TorusBump.periodicTest` in `lean/AnalysisBase/Domains/TorusWeakDerivative.lean`.
- All declarations below were compiled against the pinned Mathlib (`v4.35.0`) and `AnalysisBase.Domains.TorusWeakDerivative` in `~/.gemini/antigravity/brain/a8842fe3-8174-4592-a23c-b12e753b3e9d/scratch/DistributionsPlanScratch.lean` with zero errors.

```lean
import Mathlib
import AnalysisBase.Domains.TorusWeakDerivative
import AnalysisBase.Sobolev.Torus
import AnalysisBase.Sobolev.Cylinder

open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Distributions LineDeriv
open AnalysisBase.Domains

namespace AnalysisBase.Domains

noncomputable section

/-- The open unit cube `(0, 1)^d` in `EuclideanSpace ℝ (Fin d)` is open. -/
theorem isOpen_openUnitCube (d : ℕ) :
    IsOpen {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Ioo (0 : ℝ) 1} := by
  have h : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Ioo (0 : ℝ) 1} =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)) ⁻¹'
        Set.pi Set.univ (fun _ : Fin d => Ioo (0 : ℝ) 1) := by
    ext x; simp
  rw [h]
  exact (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous

/-- The open unit cube `(0, 1)^d` in `EuclideanSpace ℝ (Fin d)` as an element of `Opens`. -/
abbrev openUnitCubeOpens (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨{x | ∀ i, x i ∈ Ioo (0 : ℝ) 1}, isOpen_openUnitCube d⟩

/-- Every Mathlib smooth test function `φ : 𝓓(openUnitCubeOpens d, ℝ)` supported in the open
unit cube `(0, 1)^d` extends by `ℤ^d`-periodization to a `SmoothPeriodic d` test function on
`EuclideanSpace ℝ (Fin d)`. -/
abbrev smoothPeriodicOfOpenCubeTest {d : ℕ}
    (φ : 𝓓(openUnitCubeOpens d, ℝ)) : SmoothPeriodic d :=
  TorusBump.periodicTest
    (φ.contDiff.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff)
    (φ.hasCompactSupport.comp_homeomorph
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toHomeomorph)
    (by
      intro y hy i _
      have hsub : tsupport (φ ∘ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm) =
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm ⁻¹' tsupport φ :=
        tsupport_comp_eq_preimage φ
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toHomeomorph
      rw [hsub] at hy
      exact φ.tsupport_subset hy i)

/-- On the half-open Euclidean cell `(0, 1]^d`, the periodized test function
`smoothPeriodicOfOpenCubeTest φ` agrees pointwise with the original Mathlib test function `φ`. -/
theorem smoothPeriodicOfOpenCubeTest_eq_on_euclideanCell {d : ℕ}
    (φ : 𝓓(openUnitCubeOpens d, ℝ)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ euclideanCell d) :
    smoothPeriodicOfOpenCubeTest φ x = φ x := by
  sorry

/-- On the open unit cube `(0, 1)^d`, each classical coordinate derivative of
`smoothPeriodicOfOpenCubeTest φ` agrees with the directional derivative `∂_{single i 1} φ`
of the Mathlib test function `φ`. -/
theorem partialDeriv_smoothPeriodicOfOpenCubeTest_eq_on_openUnitCube {d : ℕ}
    (φ : 𝓓(openUnitCubeOpens d, ℝ)) (i : Fin d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (openUnitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))) :
    partialDeriv i (smoothPeriodicOfOpenCubeTest φ) x =
      (∂_{EuclideanSpace.single i (1 : ℝ)} φ : 𝓓(openUnitCubeOpens d, ℝ)) x := by
  sorry

/-- Integrating a torus-lifted integrable function `f ∘ torusQuotient d` against the periodization
of a test function `φ : 𝓓(openUnitCubeOpens d, ℝ)` over `euclideanCell d` equals the Mathlib
distributional pairing `Distribution.ofFun (openUnitCubeOpens d) (f ∘ torusQuotient d) volume ⊤ φ`. -/
theorem integral_euclideanCell_smoothPeriodicOfOpenCubeTest_eq_ofFun {d : ℕ}
    {f : UnitAddTorus (Fin d) → ℝ} (hf : Integrable f (torusMeasure d))
    (φ : 𝓓(openUnitCubeOpens d, ℝ)) :
    (∫ x in euclideanCell d,
      f (torusQuotient d x) * smoothPeriodicOfOpenCubeTest φ x) =
      Distribution.ofFun (openUnitCubeOpens d) (f ∘ torusQuotient d) volume ⊤ φ := by
  sorry

/-- A torus weak derivative `HasWeakDeriv i f g` induces the Mathlib distributional derivative
identity `∂_{single i 1} (ofFun (f ∘ torusQuotient d)) = ofFun (g ∘ torusQuotient d)` in
`𝓓'(openUnitCubeOpens d, ℝ)` on the open unit cube `(0, 1)^d`. -/
theorem HasWeakDeriv.lineDerivOp_ofFun_openUnitCube {d : ℕ} {i : Fin d}
    {f g : UnitAddTorus (Fin d) → ℝ} (h : HasWeakDeriv i f g) :
    ∂_{EuclideanSpace.single i (1 : ℝ)}
      (Distribution.ofFun (openUnitCubeOpens d) (f ∘ torusQuotient d) volume ⊤) =
      Distribution.ofFun (openUnitCubeOpens d) (g ∘ torusQuotient d) volume ⊤ := by
  sorry

/-- On any open set `Ω : Opens (EuclideanSpace ℝ (Fin d))`, the distributional derivative equation
`∂_{single i 1} (Distribution.ofFun Ω u volume ⊤) = Distribution.ofFun Ω g volume ⊤` for locally
integrable `u, g` is equivalent to the integration-by-parts identity against all Mathlib smooth
test functions `φ : 𝓓(Ω, ℝ)`. -/
theorem lineDerivOp_ofFun_single_eq_iff_integral {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin d)
    {u g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) (hg : LocallyIntegrableOn g Ω volume) :
    ∂_{EuclideanSpace.single i (1 : ℝ)} (Distribution.ofFun Ω u volume ⊤) =
        Distribution.ofFun Ω g volume ⊤ ↔
      ∀ φ : 𝓓(Ω, ℝ),
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * φ x) =
          -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              u x * partialDeriv i φ x) := by
  sorry

end
end AnalysisBase.Domains
```

### Readable Mathematical Statements for Group D1

1. **`smoothPeriodicOfOpenCubeTest_eq_on_euclideanCell`**: Let $\varphi \in \mathcal{D}((0,1)^d, \mathbb{R})$ be a smooth test function with compact support in the open unit cube $(0,1)^d \subset \mathbb{R}^d$. Then its $\mathbb{Z}^d$-periodization agrees with $\varphi$ at every point of the half-open fundamental cell $(0,1]^d$.
2. **`partialDeriv_smoothPeriodicOfOpenCubeTest_eq_on_openUnitCube`**: For any $\varphi \in \mathcal{D}((0,1)^d, \mathbb{R})$ and coordinate $i \in \{1,\dots,d\}$, the $i$-th classical partial derivative of the periodized test function agrees on $(0,1)^d$ with the Mathlib test-function directional derivative $\partial_{e_i}\varphi$.
3. **`integral_euclideanCell_smoothPeriodicOfOpenCubeTest_eq_ofFun`**: For any $f \in L^1(\mathbb{T}^d)$ and $\varphi \in \mathcal{D}((0,1)^d, \mathbb{R})$, the cell integral $\int_{(0,1]^d} f(q(x))\,\varphi_{\mathrm{per}}(x)\,dx$ equals the Mathlib distribution evaluation $\mathrm{ofFun}_{(0,1)^d}(f \circ q)(\varphi)$.
4. **`HasWeakDeriv.lineDerivOp_ofFun_openUnitCube`**: If $f, g : \mathbb{T}^d \to \mathbb{R}$ satisfy `HasWeakDeriv i f g` on the torus, then their lifts $f \circ q, g \circ q$ to $(0,1)^d$ satisfy the distributional derivative identity $\partial_{e_i}(\mathrm{ofFun}_{(0,1)^d}(f \circ q)) = \mathrm{ofFun}_{(0,1)^d}(g \circ q)$ in $\mathcal{D}'((0,1)^d, \mathbb{R})$.
5. **`lineDerivOp_ofFun_single_eq_iff_integral`**: For locally integrable functions $u, g \in L^1_{\mathrm{loc}}(\Omega)$ on an open set $\Omega \subseteq \mathbb{R}^d$, the distributional derivative identity $\partial_{e_i}(\mathrm{ofFun}_\Omega(u)) = \mathrm{ofFun}_\Omega(g)$ in $\mathcal{D}'(\Omega, \mathbb{R})$ holds if and only if $\int_\Omega g\,\varphi\,dx = -\int_\Omega u\,\partial_i \varphi\,dx$ for all $\varphi \in \mathcal{D}(\Omega, \mathbb{R})$.

---

## 5. Deliverable Groups (Smallest Useful First)

Each group contains 3–5 results and is mapped to its target chapter in `book/structure.toml`:

| Group | Chapter (`book/structure.toml`) | Results (2–6 per group) | New `Spec/` Definitions? | Purpose & Downstream Consumers |
|---|---|---|---|---|
| **D1. Open-cube and Euclidean test-function bridge** | `AnalysisBase/Domains` | 1. `smoothPeriodicOfOpenCubeTest_eq_on_euclideanCell`<br>2. `partialDeriv_smoothPeriodicOfOpenCubeTest_eq_on_openUnitCube`<br>3. `integral_euclideanCell_smoothPeriodicOfOpenCubeTest_eq_ofFun`<br>4. `HasWeakDeriv.lineDerivOp_ofFun_openUnitCube`<br>5. `lineDerivOp_ofFun_single_eq_iff_integral` | **None** (uses `abbrev`s unfolding to `Opens` and `TorusBump.periodicTest`) | Connects torus `SmoothPeriodic d` and `HasWeakDeriv` to Mathlib's `𝓓(Ω, ℝ)`, `Distribution.ofFun`, and `∂_{v}` on $(0,1)^d$ and general open $\Omega \subseteq \mathbb{R}^d$. |
| **D2. $C^1_c(\Omega)$ and $C^\infty_c(\Omega)$ test-function bridge for $BV(\Omega)$** | `AnalysisBase/BoundedVariation` | 1. Equivalence `ScalarTest d Ω ≃ 𝓓^{1}(⟨Ω, hΩ⟩, ℝ)` for open $\Omega$<br>2. Equivalence of `UnitField d Ω` with `{φ : 𝓓^{1}(⟨Ω, hΩ⟩, E d) // ∀ x, ‖φ x‖ ≤ 1}`<br>3. Inclusion of smooth test functions `TestFunction.monoCLM ℝ : 𝓓(⟨Ω, hΩ⟩, ℝ) →L[ℝ] 𝓓^{1}(⟨Ω, hΩ⟩, ℝ)` into `ScalarTest d Ω`<br>4. Equivalence of `variation Ω u` and `HasBVGradient Ω u D` tested against `𝓓(⟨Ω, hΩ⟩, E d)` / `𝓓(⟨Ω, hΩ⟩, ℝ)` vs. `UnitField d Ω` / `ScalarTest d Ω` | **None** (keeps Decision D4 in `Spec/BoundedVariation/Basic.lean` unchanged) | Fulfils Decision D4's deferred theorem that $C^\infty_c(\Omega)$ and $C^1_c(\Omega)$ tests define the same variation and $BV$ gradient on open $\Omega \subseteq \mathbb{R}^d$; feeds Gomes–Ricciardi and Evans–Gariepy coverage. |
| **D3. Space-time cylinder interior test-function bridge** | `AnalysisBase/Sobolev` | 1. Periodization map from `𝓓(openCylinderCubeOpens d T, ℝ)` on $(0,T) \times (0,1)^d$ to interior-time `C1PeriodicTest d`<br>2. Agreement of `HasWeakTimeDeriv` on $(0,T) \times \mathbb{T}^d$ with `∂_{(1, 0)} (Distribution.ofFun ...)` on $(0,T) \times (0,1)^d$<br>3. Agreement of `HasWeakSpaceDeriv i` with `∂_{(0, single i 1)} (Distribution.ofFun ...)` on $(0,T) \times (0,1)^d$<br>4. Equivalence of `HasWeakTimeDeriv` tested against $C^1$ periodic tests vanishing at $t \in \{0, T\}$ vs. compactly supported smooth tests in $(0,T) \times \mathbb{T}^d$ | **None** (uses Decision D3 in `Spec/Sobolev/Cylinder.lean`) | Connects cylinder Sobolev and anisotropic $BV$ time/space derivatives to Mathlib distributions on $(0,T) \times (0,1)^d$ and resolves the interior-time vs. compact-support test equivalence noted in `docs/BV_PLAN.md:112–114`. |
| **D4. Euclidean weak derivatives on open $\Omega \subseteq \mathbb{R}^d$ via `EllipticPDE` interface** | `AnalysisBase/Sobolev` | 1. Interface/exposure of `HasWeakLineDerivOn` and `HasWeakFDerivOn` on `Ω : Opens (EuclideanSpace ℝ (Fin d))` via `Distribution.ofFun` and `∂_{v}`<br>2. Uniqueness `HasWeakLineDerivOn.ae_eq` and `HasWeakFDerivOn.ae_eq` from `Distribution.ofFun_injective`<br>3. Linearity (`add`, `smul`, `sub`) and basis characterization `hasWeakFDerivOn_iff_basis`<br>4. Classical $C^1$ compatibility `hasWeakFDerivOn_fderiv` and Leibniz rule `HasWeakLineDerivOn.smul_left`<br>5. Restriction of torus `W1p d p` to `W12` / Euclidean weak derivatives on $(0,1)^d$ | **Only via `EllipticPDE` interface** (`AnalysisBase/Interface/Sobolev.lean` or `Spec/Sobolev/Domain.lean`, already planned in `docs/ELLIPTICPDE_PORT_PLAN.md`) | Exposes Euclidean weak derivatives on open sets $\Omega \subseteq \mathbb{R}^d$ using Mathlib's `Distribution.ofFun` and `LineDeriv`, serving `PDEBase/Elliptic` and Gomes–Ricciardi. |

---

## 6. Imprecisions and Subtle Points in the Sources (Stated Neutrally for the Owner)

1. **Non-integrable junk values in weak/distributional inequalities (`FerreiraGomesUcer2025` `def:weak-solution-concept`, `GomesUcer2026` `def.weak.sol`)**:
   - In `Mathlib/Analysis/Distribution/Distribution.lean:303–315`, `Distribution.ofFun Ω f μ n` returns `0` if `¬ LocallyIntegrableOn f Ω μ`, and Lean's Bochner integral `∫ x, ...` returns `0` if the integrand is not integrable.
   - As noted in `lean/Papers/FerreiraGomesUcer2025/Spec/Solutions.lean:85–87` and `paper_registry/analysis/FerreiraGomesUcer2025.md:138`, `IsWeakSolution` writes `0 ≤ ∫ x in UnitCube d, ...` without an explicit `Integrable` conjunct inside `IsWeakSolution`, relying on the ambient regularity hypotheses ($m \in L^{\bar\beta}$, $Du \in L^{\bar\gamma}$) of Theorem 3 to make the integrand integrable. Similarly, in Gomes–Üçer (`paper_registry/analysis/TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md:216`), `def.weak.sol` writes an integral "required to be well-defined" in $(-\infty, +\infty]$.
   - By contrast, `HasWeakDeriv` (`Spec/Domains/Torus.lean:73`), `HasWeakTimeDeriv` / `HasWeakSpaceDeriv` (`Spec/Sobolev/Cylinder.lean:118–131`), `HasBVGradient` (`Spec/BoundedVariation/Basic.lean:57`), and `EllipticPdes.HasWeakLineDerivOn` (`EllipticPdes/Sobolev/WeakDeriv.lean:59`) all include explicit `Integrable` or `LocallyIntegrableOn` conjuncts. Any new distributional PDE or subsolution predicate should likewise include explicit local integrability hypotheses so that `Distribution.ofFun` and `∫` are never evaluated in their junk-zero regime.
2. **Test function spaces on closed cylinders vs. open cylinders (`GomesUcer2026` and `GomesRicciardi2026`)**:
   - In Gomes–Üçer (`TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md:20, 84`) and Gomes–Ricciardi (`GomesRicciardi2026-graph.md:95, 127, 474, 498`), weak transport and distributional HJB subsolution inequalities test against functions $\varphi \in C^1(\overline{Q})$ or $\varphi \in W^{1,\infty}(Q)$ that may be nonzero at $t = 0$ or $t = T$ (with boundary trace terms $\int_{\mathbb{T}^d} m_0 \varphi(0,\cdot)$ or $\int_\Omega u_T \varphi(T,\cdot)$), whereas Mathlib's `𝓓(Ω, ℝ)` requires compact support strictly inside the open set $\Omega$.
   - Consequently, Mathlib's `𝓓(Ω, ℝ)` and `𝓓'(Ω, ℝ)` model **interior** distributional equations on $(0,T) \times \Omega$ (or $(0,T) \times (0,1)^d$), while boundary-touching tests on $[0,T] \times \mathbb{T}^d$ or $[0,T] \times \overline{\Omega}$ must remain formulated via `C1PeriodicTest d` (on the torus cylinder) or $C^1(\overline{Q})$ / trace pairings (on Euclidean cylinders), bridged to interior distributions on open sets by cutoff/density lemmas (Group D3).
3. **Abuse of notation $C^\infty_c(\mathbb{T}^d)$ in `GomesPimentelSanchezMorgado2016`**:
   - As noted in `paper_registry/analysis/GomesPimentelSanchezMorgado2015-2016.md:110`, the weak formulation in the proof of `teo:intro2` writes $\phi \in C^\infty_c(\mathbb{T}^d)$ where it means a smooth test function on the space-time cylinder $\mathbb{T}^d \times (0,T)$. Since $\mathbb{T}^d$ is compact without boundary, $C^\infty_c(\mathbb{T}^d) = C^\infty(\mathbb{T}^d)$, which is represented in our hybrid model by `SmoothPeriodic d` (spatial) and `C1PeriodicTest d` / smooth periodic cylinder tests (space-time).
4. **Complex-scalar restriction in Mathlib's `TemperedDistribution` and `MemSobolev`**:
   - Mathlib's `TemperedDistribution E F` (`𝓢'(E, F)`) and `TemperedDistribution.MemSobolev` (`Mathlib/Analysis/Distribution/Sobolev.lean:65, 147`) require `[NormedSpace ℂ F]` and operate on all of `E`. Following `plan.md` §14 ("Real scalars come first. Other scalars wait for a use"), real-valued Sobolev spaces on $\mathbb{T}^d$, $(0,T) \times \mathbb{T}^d$, and open $\Omega \subseteq \mathbb{R}^d$ should continue to use the real weak-gradient graph spaces (`W1p`, `SobolevGraph`, `EllipticPdes.H1Graph.W12`) rather than `TemperedDistribution.MemSobolev`.
