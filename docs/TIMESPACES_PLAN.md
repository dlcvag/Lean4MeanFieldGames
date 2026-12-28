# Functions of Time (`AnalysisBase/TimeSpaces`) Plan

This document plans the Banach-space-valued functions-of-time chapter (`AnalysisBase/TimeSpaces` in
`book/structure.toml`) and its bridges to the native cylinder spaces already adopted in
`lean/AnalysisBase/Sobolev/Cylinder.lean` (decision D3 in `pending_decisions.md`). The primary
textbook reference is L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), citekey
`evansPartialDifferentialEquations2010`, Section 5.9 (*Spaces involving time*, printed pp. 299–305)
and Appendix E.5 (*Bochner integrals*, printed pp. 733–734).

---

## 1. What the Papers and Textbook Coverage Need, and Native Cylinder vs. Bochner Representation

### Headline Summary

1. **No registered MFG paper requires Lions–Magenes or Aubin–Lions–Simon in its active proofs.**
   - **Lions–Magenes / Gelfand-triple calculus** (Evans, §5.9.2, Theorem 3, p. 303:
     $L^2(0,T;H^1_0(U)) \cap H^1(0,T;H^{-1}(U)) \hookrightarrow C([0,T];L^2(U))$ and
     $\frac{d}{dt}\|u(t)\|_{L^2}^2 = 2\langle u'(t), u(t)\rangle$) is needed **only** for textbook
     coverage of `evansPartialDifferentialEquations2010` (§5.9.2 Theorem 3 and §7.1 Galerkin weak
     parabolic theory). None of the registered first-order or second-order MFG papers formulates or
     passes to the limit in a $V \subset H \subset V^*$ Gelfand triple; moreover, `PARABOLIC_PLAN.md`
     Group P4 obtains periodic smooth-drift Fokker–Planck solutions by Duhamel contraction in
     $C([0,T]; C^k(\mathbb{T}^d))$, bypassing Galerkin weak solutions on the paper critical path.
   - **Aubin–Lions–Simon** appears in only two places across the `.tex` corpus:
     1. `GomesUcer2026/appendices.tex` (`L809–860`, `\subsection{Strong Compactness via the Aubin--Lions--Simon Lemma}`), which is **not `\input`-included** by `main.tex` and is explicitly marked excluded in `paper_registry/GomesUcer2026.toml`.
     2. Implicitly in `GomesPimentelSanchezMorgado2015` (`cpde_final.tex`, Corollary `cor1sec17`, `L2628–2644`, specifically `L2633`), which states that by Corollary `uregular` (`L2177`) the spatial gradient $Du^\epsilon$ is precompact in $L^2([0,T], L^2(\mathbb{T}^d))$. Because Corollary `uregular` bounds both $D^2_{xx} u^\epsilon$ and $D^2_{xt} u^\epsilon$ in $L^2((0,T)\times\mathbb{T}^d)$ (`L2179–2184`), each component $\partial_{x_i} u^\epsilon$ is bounded in isotropic $H^1((0,T)\times\mathbb{T}^d)$, so strong precompactness in $L^2((0,T)\times\mathbb{T}^d)$ already follows directly from **cylinder Rellich–Kondrachov** (`AnalysisBase.Sobolev.Cylinder.isCompact_cylinderRellich` on `main`) without Aubin–Lions.
   - For Stage I nonlocal smooth/classical fixed points (`GPV` §10.2, Proposition 10.4, p. 94), precompactness in $C([0,T]; L^2(\mathbb{T}^d))$ uses Banach-space **Arzelà–Ascoli** from Hölder equicontinuity in $L^2(\mathbb{T}^d)$ plus spatial Rellich $H^1(\mathbb{T}^d) \hookrightarrow\hookrightarrow L^2(\mathbb{T}^d)$, not $L^p$-in-time Aubin–Lions.

2. **What is genuinely needed:**
   - **Evans §5.9.2 Theorem 2** (*Calculus in an abstract space*, p. 302): Banach-valued weak time derivatives on $(0,T)$, the continuous representative $W^{1,p}(0,T; E) \hookrightarrow C([0,T]; E)$ for all $1 \le p \le \infty$, the Bochner fundamental theorem of calculus $U(t) - U(s) = \int_s^t v(\tau)\,d\tau$, almost-everywhere differentiability, and the uniform sup-norm estimate.
   - **Isometric Bochner–cylinder bridges ($1 \le p < \infty$):** $L^p(0,T; L^p(\mathbb{T}^d)) \simeq_{\mathrm{li}} L^p((0,T)\times\mathbb{T}^d)$ and $L^\gamma(0,T; W^{1,\gamma}(\mathbb{T}^d)) \simeq$ the closed spatial-weak-gradient graph in $L^\gamma((0,T)\times\mathbb{T}^d)^{1+d}$, directly serving `FerreiraGomesTada2021` (`TOP`, `DOPWS1`, `WCWS1`) and transferring reflexivity (`1 < \gamma < \infty`) from `CylinderLp` without requiring Diestel–Uhl's Radon–Nikodym property theorem for Bochner duals.
   - **Slice-integral differentiation, Grönwall/ODE flow, and $C([0,T]; E)$ compactness:** classical Leibniz differentiation of $\int_{\mathbb{T}^d} f(t,x)\,dx$, mixed-norm $L^r(0,T; L^p(\mathbb{T}^d))$ membership for continuous/smooth functions (`GomesPimentelSanchezMorgado2015`/`2016`), and Banach-valued Arzelà–Ascoli on $C([0,T]; E)$ (`GPV` §10.2).

---

### Paper-by-Paper Audit and Representation Comparison

 Stationary papers (`FerreiraGomesUcer2025`, `FerreiraGomes2018`, `GomesPatriziVoskanyan2014`, `GomesSeneci2018`, `GomesMitake2015`, `GraberMullenix2021`) have no time variable. Below is the audit of every time-dependent paper in `paper_registry/` (`ROADMAP.md` §§2–4 and `paper_registry/analysis/`).

| Paper / Source | Exact `.tex` / book citations | Time-space objects written in paper | Representation the argument actually needs |
|---|---|---|---|
| **`GomesUcer2026`** (`main.tex`; Stage C first-order local) | `def.strong.sol` (`L244–315`), `def.weak.sol` (`L329–351`), regularized VI (`L1450–1590`), uniform-in-time upper bound (`L1721–1792`), BV compactness (`L2047–2070`), one-sided time/space-time mollification (`L2235–2289`, `L2988–3033`) | Regularized problem on $W^{1,\gamma}_T([0,T]\times\mathbb{T}^d)$ (`L1452–1458`); weak limit $(m,u)$ in $BV(Q) \cap L^{q^*}(Q)$ (`L329–351`, `L2055`); slice trace $u(0,\cdot)$ and $\operatorname{ess\,sup}_t \int u_+^{\beta'+1}(t,x)\,dx$ (`L1726–1785`) | **Native cylinder spaces (D3 + L1 + L2):** `SobolevGraph d T γ`, `terminalWeakGraph d T γ`, `sliceTrace` (`CylinderTraceTheorem.lean`), `CylinderLp`, and scalar cylinder `HasAnisotropicBV` (`BV_PLAN.md`). **Zero Bochner spaces needed.** |
| **`GomesRicciardi2026`** (`final_version.tex`; Stage D optimal control / duality) | Informal `problem_mfg` (`L381`); `thm:main` (`L420–432`); terminal-zero Lipschitz tests (`L489–491`, `L1002–1018`); `defmfg` (`L779–820`); slice traces of $m$ (`pro33`, `L974–1069`); Fenchel–Rockafellar on $C^1(Q_T)$ / $C(Q_T)^*$ (`L1124–1268`); $\nabla_x u \in L^r(Q_T)$ (`L810`, `L1301`) | `L381` informally writes $u \in L^1([0,T]; W^{1,1}(\Omega))$; `defmfg` (`L780–810`) and `thm:main` (`L425`) place $(m,u) \in BV(Q_T) \times BV(Q_T)$ with $m \in L^q(Q_T)$ and $\nabla_x u \in L^r(Q_T)$ | **Native cylinder spaces:** cylinder $BV(Q_T)$, cylinder $L^q(Q_T)$ / $L^r(Q_T)$, Radon measures on $\overline{Q}_T$, and subcylinder divergence-measure normal traces on $\{t\}\times\Omega$. **Zero Bochner spaces needed.** |
| **`FerreiraGomesTada2021`** (`FGT_Jan2020.tex`; Stage C monotonic regularized & weak solutions) | `MT` (`L362–370`, `L503–595`, `L1650–1891`); `TOP` (`L375–380`); `DOPWS1` (`L430–460`); `WCWS1` (`L1910–1937`); `PAm` (`L1981–2003`); `Equtu` (`L2015–2065`); `Pwsm1`/`Pwsu1` (`L2558–2605`); `frtm1` (`L2736–2879`); `frtm2` (`L3272–3420`) | Regularized VI on $H^{2k}(\Omega_T)$ (`L510`, `L1653`); weak limit $(m,\tilde{u}) \in L^1(\Omega_T) \times L^\gamma((0,T); W^{1,\gamma}(\mathbb{T}^d))$ (`L375`, `L430`, `L1912`); reflexivity of $L^\gamma(0,T; W^{1,\gamma}(\mathbb{T}^d))$ (`L1924`); $\frac{d}{dt}\int_{\mathbb{T}^d} m(t,x)\,dx = 0$ (`L1987`); weak $L^2(\Omega_T)$ convergence of $u_\epsilon, D_x u_\epsilon$ (`L2585–2589`) | **Hybrid — cylinder proof + Bochner–cylinder isometric bridge:** regularized VI needs higher-order cylinder $H^{2k}(\Omega_T)$; weak-solution statement `TOP`/`DOPWS1` uses Bochner `Lp (Sobolev.Torus.W1p d γ) γ (volume.restrict (Ioo 0 T))`, bridged isometrically (`1 ≤ γ < ∞`) to the closed cylinder spatial-gradient graph so slicewise Poincaré (`L1917`), reflexivity (`L1924`), and cylinder integration (`L445`, `L2586`) work seamlessly. `PAm` (`L1987`) needs only 1D scalar weak derivative (`bochner_weak_time_deriv_zero_const` at $E = \mathbb{R}$). |
| **`GomesPimentelSanchezMorgado2016`** (`super-April2015.tex`; Stage II supercritical smooth solutions) | `main1` (`L369–386`); adjoint heat mixed norms (`L449–487`, `L611–616`); $\frac{d}{dt}\int m^\epsilon \ln m^\epsilon$ & $\frac{d}{dt}\int (m^\epsilon)^p$ (`L668`, `L753–761`, `L827`); $\|m\|_{L^\infty(0,T;L^p(\mathbb{T}^d))}$ (`L936–973`, `L1195–1238`) | Classical smooth periodic functions on $[0,T]\times\mathbb{T}^d$; slice ODEs + Grönwall; mixed norms $L^\infty(0,T; L^p(\mathbb{T}^d))$ and $L^1(0,T; L^{2^*}(\mathbb{T}^d))$ | **Classical slice calculus + mixed Bochner norms:** Leibniz differentiation of $\int_{\mathbb{T}^d} \varphi(m(t,x))\,dx$, `gronwall_integral_le` (`ODE-PICARD`), and `Lp (SpatialLp d p) r (volume.restrict (Ioo 0 T))` (or $\sup_{t\in[0,T]} \|m(t,\cdot)\|_{L^p}$ for continuous functions). |
| **`GomesPimentelSanchezMorgado2015`** (`cpde_final.tex`; Stage II subcritical smooth solutions) | `mtheo` (`L290–308`); parabolic $L^r_t L^p_x$ regularity `lrsqc2`–`c92` (`L309–339`, `L1598–1660`, `L1860–1937`); slice entropy/power differentiation (`L660`, `L727`, `L1033–1044`, `L1216–1224`); `uregular` (`L2177`); `cor1sec17` (`L2628–2644`) | Anisotropic Sobolev $W^{1,2}_{r,p}([0,T]\times\mathbb{T}^d)$ (`L311`) with norms in $L^r([0,T]; L^p(\mathbb{T}^d))$; precompactness of $Du^\epsilon$ in $L^2([0,T], L^2(\mathbb{T}^d))$ (`L2633`) | **Mixed Bochner $L^r_t L^p_x$ ($1 < p, r < \infty$) + cylinder Rellich (`r = p = 2`):** genuine Bochner `Lp (SpatialLp d p) r (volume.restrict (Ioo 0 T))` for $r \neq p$ parabolic estimates; `isCompact_cylinderRellich` + `bochner_lp_prod_isometryEquiv` at $r = p = 2$ for `cor1sec17` (`L2633`). |
| **`Evans2010Adjoint` & `GPV` Chs. 9–10** (Stage I–II textbook/foundational papers) | `GPV` §10.2 Prop. 10.4 (p. 94); `PARABOLIC_PLAN.md` Group P4 | Fixed-point map on $C([0,T]; L^2(\mathbb{T}^d))$ (`GPV`) or $C([0,T]; C^k(\mathbb{T}^d))$ (`PARABOLIC_PLAN.md`) | **`C(Icc 0 T, E)` + Banach Arzelà–Ascoli:** `ContinuousMap (Icc 0 T) (SpatialLp d 2)` with `continuousMap_banach_arzela_ascoli` + `TorusRellich`. |
| **Weak-strong uniqueness** (`WeakStrongUniqueness` sibling) | `WeakStrongMFG/TimeDependent/Defs.lean`, `Mollifier.lean`; `GomesUcer2026` `L2988–3033` | Iterated spacetime integrals + 1D time convolution `(f *_t \eta_\rho)` (`timeConv`, `timeConvST`) | **Native cylinder spaces + 1D time mollification** (already compatible with `CylinderLp`). |
| **`Evans2010` book coverage** (`ROADMAP.md` §5, `plan.md` §14) | Appendix E.5 Thms 7–8 (pp. 733–734); §5.9.2 Thms 2, 3, 4 (pp. 302–304) | Pettis measurability, Bochner integral, $W^{1,p}(0,T; X) \hookrightarrow C([0,T]; X)$, $L^2(0,T; H^1_0) \cap H^1(0,T; H^{-1}) \hookrightarrow C([0,T]; L^2)$, higher $H^m$ interpolation | **Full `AnalysisBase/TimeSpaces` chapter:** Group T1 covers §5.9.2 Thm 2; Group T3 covers §E.5 Thms 7–8; deferred Group T4 covers §5.9.2 Thms 3–4. |

### Comparison with Decision D3 (`Cylinder.lean`)

Decision D3 (`pending_decisions.md` and `docs/CYLINDER_SOBOLEV.md`) defines isotropic space-time
Sobolev spaces directly on $(0,T)\times\mathbb{T}^d$ with product measure `cylinderMeasure d T`,
avoiding iterated `Lp` quotients and non-separability of $L^\infty(\mathbb{T}^d)$ when $p = \infty$.
That choice remains strictly superior whenever time and space share a single exponent ($p = r$) or
when $p = \infty$ or $BV(Q_T)$ is involved (`GomesUcer2026`, `GomesRicciardi2026`, regularized
`FerreiraGomesTada2021`). Conversely, `AnalysisBase/TimeSpaces` is the right home for:
1. Abstract Banach-valued time calculus $W^{1,p}(0,T; E) \hookrightarrow C([0,T]; E)$ (Evans §5.9.2 Theorem 2) and ODE/Grönwall tools (`ODE-PICARD`),
2. Mixed-exponent norms $L^r(0,T; L^p(\mathbb{T}^d))$ ($r \neq p$, `GomesPimentelSanchezMorgado2015`/`2016`) and Banach-valued continuous-in-time spaces $C([0,T]; E)$ (`GPV` §10.2), and
3. The isometric bridge ($1 \le p < \infty$) identifying Bochner $L^p(0,T; L^p(\mathbb{T}^d))$ and $L^p(0,T; W^{1,p}(\mathbb{T}^d))$ with their cylinder counterparts (`FerreiraGomesTada2021`).

---

## 2. Existing Declarations in Mathlib, `lean/`, and Read-Only Siblings

All declaration names below were verified directly against `.lake/packages/mathlib/Mathlib`, this
repository's `lean/`, `main`, and the read-only siblings under `~/WorkLocal/lean4mfg/`.

### 2.1 Pinned Mathlib (`v4.35.0-56a005855ea1`)

- **Strong measurability and Pettis's theorem (Evans §E.5 Theorem 7, p. 733):**
  - `MeasureTheory.StronglyMeasurable`, `MeasureTheory.AEStronglyMeasurable`
  - `MeasureTheory.stronglyMeasurable_iff_measurable_separable`
    (`Mathlib/MeasureTheory/Function/StronglyMeasurable/Basic.lean:713`)
  - `MeasureTheory.aestronglyMeasurable_iff_aemeasurable_separable`
    (`Mathlib/MeasureTheory/Function/AEStronglyMeasurable.lean:645`)
  - `MeasureTheory.aestronglyMeasurable_iff_aemeasurable` (for `[SecondCountableTopology β]`, `:496`)
- **Bochner integral and Bochner's theorem (Evans §E.5 Theorem 8, p. 734):**
  - `MeasureTheory.Integrable`, `MeasureTheory.IntegrableOn`, `MeasureTheory.LocallyIntegrableOn`
  - `MeasureTheory.integrable_norm_iff` (`Mathlib/MeasureTheory/Integral/Bochner/Basic.lean`)
  - `MeasureTheory.norm_integral_le_integral_norm`
    (`Mathlib/MeasureTheory/Integral/Bochner/Basic.lean:972`)
  - `ContinuousLinearMap.integral_comp_comm`
    (`Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean:70`)
- **Bochner $L^p(\mu; E)$ spaces and product Fubini:**
  - `MeasureTheory.MemLp`, `MeasureTheory.eLpNorm`, `MeasureTheory.Lp`
    (`Mathlib/MeasureTheory/Function/LpSpace/Basic.lean`)
  - `MeasureTheory.Lp.instSecondCountableTopology` (separability of `Lp E p μ` when `p ≠ ∞` and `μ` has separable $\sigma$-algebra and `E` is second-countable)
  - `MeasureTheory.integrable_prod_iff` (`Mathlib/MeasureTheory/Integral/Prod.lean:230`),
    `MeasureTheory.integral_prod` (`:443`), `MeasureTheory.integral_prod_symm` (`:466`)
- **Banach-valued interval calculus, Lebesgue differentiation, and du Bois-Reymond:**
  - `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` and
    `ae_eq_zero_of_integral_contDiff_smul_eq_zero`
    (`Mathlib/Analysis/Distribution/AEEqOfIntegralContDiff.lean:186, 205`) — **already proved for an arbitrary real Banach space `F` (`[NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]`)**
  - `LocallyIntegrable.ae_hasDerivAt_integral` and
    `IntervalIntegrable.ae_hasDerivAt_integral`
    (`Mathlib/MeasureTheory/Integral/IntervalIntegral/LebesgueDifferentiationThm.lean:39, 67`) — **already proved for an arbitrary real Banach space `E`**
  - `intervalIntegral.integral_hasDerivAt_right` and `intervalIntegral.integral_eq_sub_of_hasDerivAt`
    (`Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean:725`)
  - `intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt`
    (`Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean:186`)
  - `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
    (`Mathlib/Analysis/Calculus/ParametricIntegral.lean:284`)
- **Convolution, ODEs, Grönwall, and Arzelà–Ascoli:**
  - `MeasureTheory.AEStronglyMeasurable.convolution` (`Mathlib/Analysis/Convolution.lean:520`),
    `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`
    (`Mathlib/Analysis/Calculus/BumpFunction/Convolution.lean:103`)
  - `le_gronwallBound_of_liminf_deriv_right_le`, `norm_le_gronwallBound_of_norm_deriv_right_le`,
    `ODE_solution_unique` (`Mathlib/Analysis/ODE/Gronwall.lean`)
  - `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`
    (`Mathlib/Analysis/ODE/PicardLindelof.lean`)
  - `BoundedContinuousFunction.arzela_ascoli`, `BoundedContinuousFunction.arzela_ascoli₁`,
    `BoundedContinuousFunction.arzela_ascoli₂`
    (`Mathlib/Topology/ContinuousMap/Bounded/ArzelaAscoli.lean:31, 91, 110`)

### 2.2 Project `lean/` (`TIMESPACES-PLAN` and `main`)

- **`AnalysisBase.Sobolev.Cylinder`** (`lean/AnalysisBase/Sobolev/Cylinder.lean`, core definitions in `lean/AnalysisBase/Spec/Sobolev/Cylinder.lean` on `main`):
  `cylinderMeasure`, `CylinderLp`, `cylinder_fubini`, `C1PeriodicTest`, `HasWeakTimeDeriv`,
  `HasWeakSpaceDeriv`, `HasWeakTimeDeriv.unique`, `HasWeakSpaceDeriv.unique`, `weakGraph`,
  `SobolevGraph`, `terminalWeakGraph`, `sobolevGraph_reflexive`, `terminalWeakGraph_reflexive`,
  `valueMap`, `timeDerivativeMap`, `spaceDerivativeMap`.
- **`AnalysisBase.Sobolev.CylinderTrace`** (`lean/AnalysisBase/Sobolev/CylinderTrace.lean`):
  `SpatialLp`, `IsTimeRepresentative`, `IsTimeRepresentative.unique`, `terminalPrimitive`,
  `terminalPrimitive_absolutelyContinuous` (built on private Banach-valued
  `primitive_absolutelyContinuous`), `terminalPrimitive_continuousOn`,
  `terminalPrimitive_ae_hasDerivAt`.
- **`AnalysisBase.Sobolev.CylinderGreen`** (`lean/AnalysisBase/Sobolev/CylinderGreen.lean`):
  `green_deriv`, `green`, `green_holder`, `green_c1`, `spatial_green_c1`, `c1SobolevGraph`.
- **`AnalysisBase.Sobolev.CylinderRepresentative`** (`lean/AnalysisBase/Sobolev/CylinderRepresentative.lean`):
  `scalarTerminalPrimitive`, `timeMean`, `terminalTraceFun`, `canonicalRep`,
  `HasWeakTimeDeriv.ae_eq_canonicalRep`, `eLpNorm_intervalSlice_le`, `canonicalTimeRep`,
  `continuousOn_canonicalTimeRep`, `HasWeakTimeDeriv.isTimeRepresentative_canonicalTimeRep`
  (constructs a continuous representative in `SpatialLp d p` for all $1 \le p \le \infty$).
- **`AnalysisBase.Sobolev.CylinderTraceTheorem`** (`lean/AnalysisBase/Sobolev/CylinderTraceTheorem.lean`):
  `sobolevTimeRep`, `sliceTrace`, `terminalTrace`, `initialTrace`, `sliceTrace_c1`,
  `mem_terminalWeakGraph_iff_terminalTrace_eq_zero`, `ker_terminalTrace`, `sobolev_time_green`.
- **Additional `main` modules:** `AnalysisBase.Sobolev.Cylinder.isCompact_cylinderRellich`
  (`CylinderRellich.lean`), `CylinderDensity.lean`, `CylinderDual.lean`, `CylinderPoincare.lean`,
  `AnalysisBase.Lp.MinkowskiIntegral` (`MinkowskiIntegral.lean`, `MinkowskiIntegralTop.lean`).

### 2.3 Read-Only Siblings and External Repositories

- **`ODE-PICARD`** (`~/WorkLocal/lean4mfg/delegated/ODE-PICARD/lean/AnalysisBase/TimeSpaces/CauchyLipschitz.lean`):
  already establishes `namespace AnalysisBase.TimeSpaces` and proves
  `AnalysisBase.TimeSpaces.gronwall_integral_le`,
  `AnalysisBase.TimeSpaces.lipschitz_flow_stability`, and
  `AnalysisBase.TimeSpaces.exists_unique_global_cauchy_lipschitz` (Brezis §7.2, Theorem 7.3).
- **`INTERVAL-WEAK-DERIVATIVE` and `INTERVAL-SOBOLEV-*`** (`~/WorkLocal/lean4mfg/delegated/INTERVAL-WEAK-DERIVATIVE/lean/AnalysisBase/Sobolev/IntervalWeakDerivative.lean`):
  proves scalar 1D weak-derivative lemmas (`interval_weak_derivative_zero_constant`,
  `interval_primitive_weak_derivative`, `interval_sobolev_continuous_representative`,
  `interval_w1_infty_iff_lipschitz`) using **inline** weak-derivative hypotheses (zero new `Spec/` definitions).
- **`WeakStrongUniqueness`** (`~/WorkLocal/lean4mfg/siblings/WeakStrongUniqueness/WeakStrongMFG/TimeDependent/`):
  `Defs.lean` defines ad hoc predicates `spacetimeIntegral`, `tderiv`, `HasTimeDerivST`,
  `HasSpatialWeakGradST`, `MemLST`, `MemBochnerSobolevST`, `SmoothPeriodicST`; `Mollifier.lean`
  defines 1D shifted mollifiers `psiRho`, `phiRho`, `timeConv`, `timeConvST`, and `timeConv_adjoint`.
- **`EllipticPDE-0ccb4cf`** (`~/WorkLocal/lean4mfg/external/EllipticPDE-0ccb4cf/lean/EllipticPdes/Form/Hneg.lean`):
  `gradFlip` and Evans §5.9.1 Theorem 1 characterization of $H^{-1}(\Omega)$ (time-independent).
- **`TauCeti`**: empty placeholder repository (no `.lean` files).

---

## 3. First Useful Group (Group T1): Proposed Exact Lean 4 Statements

### Setting and Definition Choice (`plan.md` §14)

- **Setting:** General real Banach space `{E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]` on the bounded time interval `(0, T)` (`0 < T`), for **all** exponents `1 ≤ p ≤ ∞` (`{p : ℝ≥0∞} (hp : 1 ≤ p)`). No spatial geometry enters Evans §5.9.2 Theorem 2, and every paper/textbook instantiation (`E = ℝ` in `FerreiraGomesTada2021` `PAm`, `E = SpatialLp d p`, `E = Sobolev.Torus.W1p d p`, or abstract Banach `X` in Evans §5.9.2) is an immediate specialization.
- **No new `Spec/` definition required:** Per `plan.md` §14 (*"Predicate wrappers such as `MemLpOn` stay out"*) and matching `IntervalWeakDerivative.lean`, weak time differentiability on `(0, T)` is stated inline via `MemLp` / `LocallyIntegrableOn` and the standard Bochner integration-by-parts identity
  $$\int_0^T \varphi'(t)\,u(t)\,dt = -\int_0^T \varphi(t)\,v(t)\,dt \qquad \forall \varphi \in C_c^\infty(0, T).$$
  Because `tsupport φ ⊆ Ioo 0 T` is compact inside `(0, T)` and `MemLp` on `(0, T)` ($0 < T$, $1 \le p$) implies `IntegrableOn` on `(0, T)`, both interval integrals on `0..T` are non-vacuously integrable. Notice also that `bochner_weak_time_deriv_zero_const` assumes only `ContDiff ℝ ∞ φ` tests (matching Evans §5.9.2 eq. (7), p. 301), while `bochner_primitive_has_weak_time_deriv` proves the identity against all `ContDiff ℝ 1 φ` tests — establishing automatically that $C_c^\infty(0,T)$ and $C_c^1(0,T)$ weak time derivatives coincide.
  *(If a bundled Banach space $W^{1,p}(0,T; E)$ is ever desired later as the domain of a continuous linear operator, it should be proposed separately for owner approval as the closed graph submodule of `Lp E p (volume.restrict (Ioo 0 T)) × Lp E p (volume.restrict (Ioo 0 T))`; no paper or Group T1–T3 theorem needs that wrapper.)*
- **Proof route note:** Combining Mathlib's Banach-valued `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, the bump-antiderivative reduction from `IntervalWeakDerivative.lean`, Bochner Fubini (`MeasureTheory.integral_prod`) on `(0, T) × (0, T)` for `t ↦ ∫ s in 0..t, v s`, Banach-valued `IntervalIntegrable.ae_hasDerivAt_integral`, and `‖∫ s in x..y, v s‖ ≤ ∫ s in x..y, ‖v s‖` proves all 6 theorems for all $1 \le p \le \infty$ with **zero mollification** (avoiding Evans's $p = \infty$ mollification gap noted in §5.1).

### Compiled Lean 4 Statements (Target: `Challenges/AnalysisBase/TimeSpaces/WeakTimeDerivative.lean`)

All six declarations below were compiled cleanly (`0` errors, `6` `declaration uses 'sorry'` warnings)
against the pinned Mathlib via `lake env lean` in an external scratch file outside the repository.

```lean
/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Banach-Space-Valued Weak Time Derivatives and Continuous Representatives

Target statements for Group T1 of `AnalysisBase.TimeSpaces`, formalizing weak time derivatives of
Banach-space-valued functions on `(0, T)` and Evans, *Partial Differential Equations* (2nd ed.,
2010), Section 5.9.2, Theorem 2 (*Calculus in an abstract space*, printed p. 302).
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace AnalysisBase.TimeSpaces

/-- **Uniqueness of Banach-valued weak time derivatives.** If `v₁, v₂ : ℝ → E` are both weak time
derivatives of `u : ℝ → E` on `(0, T)` tested against `C_c^∞(0, T)`, then `v₁ = v₂` almost
everywhere on `(0, T)`. -/
theorem bochner_weak_time_deriv_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) {u v₁ v₂ : ℝ → E}
    (hu : LocallyIntegrableOn u (Ioo 0 T) volume)
    (hv₁ : LocallyIntegrableOn v₁ (Ioo 0 T) volume)
    (hv₂ : LocallyIntegrableOn v₂ (Ioo 0 T) volume)
    (h₁ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      ∫ t in 0..T, deriv φ t • u t = -∫ t in 0..T, φ t • v₁ t)
    (h₂ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      ∫ t in 0..T, deriv φ t • u t = -∫ t in 0..T, φ t • v₂ t) :
    v₁ =ᵐ[volume.restrict (Ioo 0 T)] v₂ := by
  sorry

/-- **Zero weak time derivative implies almost everywhere constant.** If `u ∈ L¹_loc(0, T; E)` has
vanishing weak time derivative against all `φ ∈ C_c^∞(0, T)`, then `u` agrees almost everywhere on
`(0, T)` with a constant vector `c : E`. -/
theorem bochner_weak_time_deriv_zero_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) {u : ℝ → E}
    (hu : LocallyIntegrableOn u (Ioo 0 T) volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      ∫ t in 0..T, deriv φ t • u t = 0) :
    ∃ c : E, u =ᵐ[volume.restrict (Ioo 0 T)] fun _ => c := by
  sorry

/-- **Bochner primitive has weak and almost-everywhere time derivative.** For `v ∈ L¹(0, T; E)`,
the Bochner primitive `t ↦ ∫ s in 0..t, v s` is continuous on `[0, T]`, integrable on `(0, T)`,
differentiable almost everywhere on `(0, T)` with derivative `v`, and has weak time derivative `v`
against all `C_c¹(0, T)` test functions. -/
theorem bochner_primitive_has_weak_time_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) {v : ℝ → E}
    (hv : IntegrableOn v (Ioo 0 T) volume) :
    ContinuousOn (fun t => ∫ s in 0..t, v s) (Icc 0 T) ∧
      IntegrableOn (fun t => ∫ s in 0..t, v s) (Ioo 0 T) volume ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt (fun τ => ∫ s in 0..τ, v s) (v t) t) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
        ∫ t in 0..T, deriv φ t • (∫ s in 0..t, v s) = -∫ t in 0..T, φ t • v t) := by
  sorry

/-- **Continuous representative and fundamental theorem of calculus for `W^{1,p}(0, T; E)`**
(Evans, Section 5.9.2, Theorem 2(i)–(ii), p. 302). For `0 < T`, `1 ≤ p ≤ ∞`, and
`u, v ∈ L^p(0, T; E)` such that `v` is the weak time derivative of `u`, there exists a continuous
curve `U : ℝ → E` on `[0, T]` agreeing with `u` almost everywhere on `(0, T)`, satisfying
`U t = U s + ∫ τ in s..t, v τ` for all `s, t ∈ [0, T]` and `HasDerivAt U (v t) t` for almost every
`t ∈ (0, T)`. Moreover, any two continuous representatives on `[0, T]` agree on `[0, T]`. -/
theorem bochner_w1p_continuous_representative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} (hp : 1 ≤ p) {u v : ℝ → E}
    (hu : MemLp u p (volume.restrict (Ioo 0 T)))
    (hv : MemLp v p (volume.restrict (Ioo 0 T)))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      ∫ t in 0..T, deriv φ t • u t = -∫ t in 0..T, φ t • v t) :
    ∃ U : ℝ → E, ContinuousOn U (Icc 0 T) ∧
      u =ᵐ[volume.restrict (Ioo 0 T)] U ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, U t = U s + ∫ τ in s..t, v τ) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt U (v t) t) ∧
      (∀ V : ℝ → E, ContinuousOn V (Icc 0 T) → u =ᵐ[volume.restrict (Ioo 0 T)] V →
        EqOn V U (Icc 0 T)) := by
  sorry

/-- **Uniform norm bound `W^{1,p}(0, T; E) ↪ C([0, T]; E)`** (Evans, Section 5.9.2,
Theorem 2(iii), p. 302). If `U : ℝ → E` is continuous on `[0, T]`, agrees almost everywhere on
`(0, T)` with `u ∈ L^p(0, T; E)`, and satisfies `U t = U s + ∫ τ in s..t, v τ` on `[0, T]` for
`v ∈ L^p(0, T; E)` (`1 ≤ p ≤ ∞`), then for every `t ∈ [0, T]`,
`‖U t‖ ≤ T ^ (-p.toReal⁻¹) * ‖u‖_{L^p(0,T;E)} + T ^ (1 - p.toReal⁻¹) * ‖v‖_{L^p(0,T;E)}`. -/
theorem bochner_w1p_sup_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} (hp : 1 ≤ p) {u v U : ℝ → E}
    (hu : MemLp u p (volume.restrict (Ioo 0 T)))
    (hv : MemLp v p (volume.restrict (Ioo 0 T)))
    (hU_cont : ContinuousOn U (Icc 0 T))
    (hU_ae : u =ᵐ[volume.restrict (Ioo 0 T)] U)
    (hU_ftc : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, U t = U s + ∫ τ in s..t, v τ) :
    ∀ t ∈ Icc 0 T,
      ‖U t‖ ≤ T ^ (-p.toReal⁻¹) * (eLpNorm u p (volume.restrict (Ioo 0 T))).toReal +
        T ^ (1 - p.toReal⁻¹) * (eLpNorm v p (volume.restrict (Ioo 0 T))).toReal := by
  sorry

/-- **Classical differentiability implies weak time differentiability.** If `u : ℝ → E` is
continuous on `[0, T]`, has classical derivative `v t` at every `t ∈ (0, T)` with
`v ∈ L¹(0, T; E)`, then `v` is the weak time derivative of `u` against all `C_c¹(0, T)` test
functions. -/
theorem bochner_hasWeakTimeDeriv_of_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) {u v : ℝ → E}
    (hu_cont : ContinuousOn u (Icc 0 T))
    (hv_int : IntegrableOn v (Ioo 0 T) volume)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt u (v t) t) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      ∫ t in 0..T, deriv φ t • u t = -∫ t in 0..T, φ t • v t := by
  sorry

end AnalysisBase.TimeSpaces
```

---

## 4. Ordered Deliverable Groups (2–6 Results Each)

*(Prerequisite already built in sibling `ODE-PICARD`, chapter `AnalysisBase/TimeSpaces`, 3 results:*
`gronwall_integral_le`, `lipschitz_flow_stability`, `exists_unique_global_cauchy_lipschitz`.)*

### Group T1 — Banach-Valued Weak Time Derivatives and Evans §5.9.2 Theorem 2
- **Chapter (`book/structure.toml`):** `AnalysisBase/TimeSpaces` (`Functions of Time`)
- **Size:** 6 results (compiled above in §3; **0** new `Spec/` definitions)
- **Results:**
  1. `bochner_weak_time_deriv_unique`
  2. `bochner_weak_time_deriv_zero_const`
  3. `bochner_primitive_has_weak_time_deriv`
  4. `bochner_w1p_continuous_representative` (Evans §5.9.2 Theorem 2(i)–(ii), p. 302)
  5. `bochner_w1p_sup_norm_le` (Evans §5.9.2 Theorem 2(iii), p. 302)
  6. `bochner_hasWeakTimeDeriv_of_hasDerivAt`
- **Unlocks:** Evans §5.9.2 Theorem 2 book coverage; conservation of mass `PAm` in `FerreiraGomesTada2021` (`L1981–2003`); abstract foundation for Group T2's compatibility with `CylinderRepresentative` and Group T4's Gelfand-triple calculus.

### Group T2 — Bochner–Cylinder $L^p$ and Spatial-Sobolev Isometric Bridges ($1 \le p < \infty$)
- **Chapter (`book/structure.toml`):** `AnalysisBase/TimeSpaces` (`Functions of Time`)
- **Size:** 4 results (**0** required `Spec/` definitions; optional owner-approved `SpatialSobolevGraph d T p` submodule alias in `Spec/Sobolev/Cylinder.lean` if desired)
- **Results:**
  1. `bochner_lp_cylinder_isometryEquiv`: for $0 < T$ and $1 \le p < \infty$ (`hp : 1 ≤ p`, `hp_top : p ≠ ⊤`), linear isometric equivalence `Lp (SpatialLp d p) p (volume.restrict (Ioo 0 T)) ≃ₗᵢ[ℝ] CylinderLp d T p` via Tonelli/Fubini and second-countability of `SpatialLp d p`.
  2. `bochner_w1p_torus_cylinder_equiv`: for $0 < T$ and $1 \le p < \infty$, topological/isometric linear equivalence between `Lp (Sobolev.Torus.W1p d p) p (volume.restrict (Ioo 0 T))` and the closed submodule `{ (u, g) : CylinderLp d T p × (Fin d → CylinderLp d T p) | ∀ i, HasWeakSpaceDeriv i (u : _) (g i : _) }`, plus its reflexivity corollary for $1 < p < \infty$.
  3. `bochner_sobolevGraph_time_deriv_iff`: for $0 < T$ and $1 \le p < \infty$, `(u, v, g) ∈ SobolevGraph d T p` if and only if the corresponding curves `u_B, v_B : Lp (SpatialLp d p) p (volume.restrict (Ioo 0 T))` satisfy the Group T1 Bochner weak time derivative identity and spatial gradient membership, identifying `sobolevTimeRep` (`CylinderTraceTheorem.lean`) with `bochner_w1p_continuous_representative`.
  4. `continuous_periodic_memLp_bochner_mixed`: for `u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ` continuous on `[0, T] × ℝ^d` and $\mathbb{Z}^d$-periodic in space, the slice curve `t ↦ SpatialLp.ofContinuous u t` is continuous on `Icc 0 T` into `SpatialLp d p` ($1 \le p \le \infty$) and belongs to `MemLp · r (volume.restrict (Ioo 0 T))` for all $1 \le r \le \infty$.
- **Unlocks:** Exact statement fidelity and reflexivity for `FerreiraGomesTada2021` (`TOP` `L375`, `DOPWS1` `L430`, `WCWS1` `L1912–1925`), mixed-norm `MemLp` setup for `GomesPimentelSanchezMorgado2015`/`2016`, and `cor1sec17` (`GPS2015` `L2633`) via `CylinderRellich`.

### Group T3 — Slice Differentiation, $C([0,T]; E)$ Compactness, and Pettis/Bochner Packaging
- **Chapter (`book/structure.toml`):** `AnalysisBase/TimeSpaces` (`Functions of Time`)
- **Size:** 4 results (**0** new `Spec/` definitions)
- **Results:**
  1. `hasDerivAt_torus_integral_of_c1`: Leibniz rule $\frac{d}{dt} \int_{\mathbb{T}^d} f(t,x)\,dx = \int_{\mathbb{T}^d} \partial_t f(t,x)\,dx$ for spatially periodic functions continuous in $(t,x)$ with continuous $\partial_t f$ on $[0,T]\times\mathbb{R}^d$.
  2. `continuousMap_banach_arzela_ascoli`: relative compactness in `C(Icc 0 T, E)` of a family $\mathcal{F}$ that is equicontinuous on `Icc 0 T` and has relatively compact slice `{f t | f ∈ F}` in `E` for each `t ∈ Icc 0 T` (wrapping `BoundedContinuousFunction.arzela_ascoli`).
  3. `bochner_pettis_characterization` (Evans, Appendix E.5, Theorem 7, p. 733): `AEStronglyMeasurable f μ` iff `f` is weakly measurable (`∀ ℓ : StrongDual ℝ E, AEMeasurable (ℓ ∘ f) μ`) and almost-separably valued.
  4. `bochner_integral_norm_and_clm_comm` (Evans, Appendix E.5, Theorem 8 & Corollary, p. 734): packaged equivalence `Integrable f μ ↔ AEStronglyMeasurable f μ ∧ Integrable (fun t => ‖f t‖) μ`, norm triangle inequality, and commutation with continuous linear maps / `StrongDual ℝ E`.
- **Unlocks:** Entropy/power slice ODEs in `GomesPimentelSanchezMorgado2015` (`L660, L1033, L1216`) and `2016` (`L668, L753, L827`), Schauder compactness on `C([0,T]; L^2(\mathbb{T}^d))` in `GPV` §10.2 Prop. 10.4 (when paired with `TorusRellich`), and complete Evans Appendix E.5 book coverage.

### Group T4 (Deferred — Book Coverage Only) — Gelfand-Triple Calculus (Lions–Magenes) & Optional Aubin–Lions
- **Chapter (`book/structure.toml`):** `AnalysisBase/TimeSpaces` (`Functions of Time`)
- **Size:** 4 results (may introduce 1 owner-approved Gelfand-triple structure or inline dense-embedding hypotheses when scheduled)
- **Priority:** Deferred behind Groups T1–T3 and behind active MFG paper milestones; needed for Evans §5.9.2 Theorems 3–4 and §7.1 Galerkin weak parabolic coverage.
- **Results:**
  1. `gelfand_triple_continuous_representative` (Evans §5.9.2 Theorem 3(i), p. 303): for a separable Hilbert space $V$ continuously and densely embedded in a Hilbert space $H$, $u \in L^2(0,T; V)$ with $u' \in L^2(0,T; V^*)$ admits a unique representative $U \in C([0,T]; H)$ (proved by even reflection across $0$ and $T$ + 1D mollification).
  2. `gelfand_triple_norm_sq_absolutelyContinuous` (Evans §5.9.2 Theorem 3(ii), p. 303): $t \mapsto \|U(t)\|_H^2$ is absolutely continuous on $[0,T]$ with $\frac{d}{dt}\|U(t)\|_H^2 = 2\langle u'(t), u(t)\rangle_{V^*,V}$ a.e. and $\|U(t)\|_H^2 - \|U(s)\|_H^2 = 2\int_s^t \langle u'(\tau), u(\tau)\rangle\,d\tau$.
  3. `gelfand_triple_sup_norm_le` (Evans §5.9.2 Theorem 3(iii), p. 303): $\max_{0 \le t \le T} \|U(t)\|_H \le C\big(\|u\|_{L^2(0,T;V)} + \|u'\|_{L^2(0,T;V^*)}\big)$, specialized to torus $H^1(\mathbb{T}^d) \subset L^2(\mathbb{T}^d) \subset (H^1(\mathbb{T}^d))^*$ and $H^1_0(U) \subset L^2(U) \subset H^{-1}(U)$.
  4. `hilbert_scale_higher_time_continuity` (Evans §5.9.2 Theorem 4, p. 304): $L^2(0,T; H^{m+2}) \cap H^1(0,T; H^m) \hookrightarrow C([0,T]; H^{m+1})$. *(If Simon's $L^p$ Aubin–Lions theorem is ever wanted later for textbook completeness, add it as a separate optional batch after Group T4.)*

---

## 5. Source Imprecisions and Subtle Points for the Owner

1. **Evans §5.9.2, Theorem 2, Step 1 (`p = ∞` mollification claim, printed p. 302):**
   Theorem 2 allows $1 \le p \le \infty$, and Step 1 writes that for $\mathbf{u}^\varepsilon = \eta_\varepsilon * \mathbf{u}$, *"$\mathbf{u}^\varepsilon \to \mathbf{u}$ in $L^p(0,T;X)$ and $(\mathbf{u}^\varepsilon)' \to \mathbf{u}'$ in $L^p_{\mathrm{loc}}(0,T;X)$."* For $p = \infty$, standard mollifiers do not converge in the $L^\infty$ norm for arbitrary $L^\infty$ functions. Because $(0,T)$ has finite measure, $W^{1,\infty}(0,T;X) \subseteq W^{1,1}(0,T;X)$ salvages parts (i)–(ii), and our proposed mollification-free Bochner-primitive proof in §3 establishes parts (i)–(iii) directly for all $1 \le p \le \infty$.
2. **Evans §5.9.2, Theorem 3, Step 1 (extension across `0` and `T`, printed p. 303):**
   Step 1 writes *"Extend $\mathbf{u}$ to the larger interval $[-\sigma, T+\sigma]$ for $\sigma > 0$, and define the regularizations $\mathbf{u}^\varepsilon = \eta_\varepsilon * \mathbf{u}$, as in the earlier proof."* In Theorem 2's proof ("the earlier proof", p. 302), $\mathbf{u}$ was extended by $\mathbf{0}$ outside $[0,T]$, so $(\mathbf{u}^\varepsilon)' = \eta_\varepsilon * \mathbf{u}'$ held only on $(\varepsilon, T - \varepsilon)$. However, Step 2 of Theorem 3 integrates $\frac{d}{dt}\|\mathbf{u}^\varepsilon(t) - \mathbf{u}^\delta(t)\|_{L^2(U)}^2$ all the way to the endpoints $0$ and $T$ to deduce uniform Cauchy convergence on $[0,T]$. Zero-extension introduces Dirac jumps at $0$ and $T$; a formal proof of Group T4 must extend $\mathbf{u}$ across $0$ and $T$ by **even reflection** (localized with a smooth partition of unity on $[0,T]$), which preserves weak time differentiability on $(-\sigma, T+\sigma)$.
3. **Evans §5.9.2 function vs. equivalence-class phrasing (printed pp. 301–303):**
   Evans defines $L^p(0,T;X)$ in terms of individual functions $\mathbf{u} : [0,T] \to X$ and states Theorem 2(i) and Theorem 3(i) as *"$\mathbf{u} \in C([0,T];X)$ (after possibly being redefined on a set of measure zero)"*. In Lean/Mathlib, raw functions use `MemLp u p (volume.restrict (Ioo 0 T))` with an existential continuous representative `U` satisfying `ContinuousOn U (Icc 0 T)` and `u =ᵐ[volume.restrict (Ioo 0 T)] U` (as written in §3), whereas `Lp E p μ` is the `=ᵐ`-quotient.
4. **Non-equivalence of Bochner $L^\infty(0,T; L^\infty(\mathbb{T}^d))$ and cylinder $L^\infty((0,T)\times\mathbb{T}^d)$:**
   Because $L^\infty(\mathbb{T}^d)$ is not separable, Pettis's theorem does not identify bounded measurable functions on $(0,T)\times\mathbb{T}^d$ with Bochner strongly measurable maps into $L^\infty(\mathbb{T}^d)$ (for example, $f(t,x) = \mathbf{1}_{\{x_1 < t\}}$ on $(0,1)\times\mathbb{T}^1$ lies in `CylinderLp 1 1 ⊤`, yet $\|f(t,\cdot) - f(s,\cdot)\|_{L^\infty} = 1$ for $t \neq s$, so $t \mapsto f(t,\cdot)$ has non-separable essential range in $L^\infty(\mathbb{T}^1)$). Hence Group T2.1's Bochner–cylinder isometric bridge rightly requires `p ≠ ⊤`, while D3's scalar `CylinderRepresentative` already covers $p = \infty$ on the cylinder, and continuous functions in `GPS2015`/`GPS2016` belong to `Lp (SpatialLp d p) r` for all $1 \le p, r \le \infty$ because continuity on compact `[0, T]` forces separable range (Group T2.4).
5. **`FerreiraGomesTada2021` (`FGT_Jan2020.tex` `L375, L430, L1910–1925, L2585–2589`) Bochner notation vs. cylinder usage:**
   Theorem `TOP` (`L375`) and Definition `DOPWS1` (`L430`) state $\tilde{u} \in L^\gamma((0,T); W^{1,\gamma}(\mathbb{T}^d))$, and `WCWS1` (`L1924`) extracts a weakly convergent subsequence by invoking reflexivity of $L^\gamma((0,T); W^{1,\gamma}(\mathbb{T}^d))$ ($1 < \gamma < \infty$), whereas `DOPWS1` (`L445–455`) and `Pwsu1` (`L2585–2589`) integrate and pass to weak limits on the cylinder $\Omega_T = [0,T]\times\mathbb{T}^d$. Proving Bochner reflexivity directly in Mathlib would require formalizing the Radon–Nikodym property / $(L^p(X))^* \cong L^{p'}(X^*)$ theorem (Diestel–Uhl), whereas Group T2.2's isometric equivalence with the closed spatial-gradient graph in `CylinderLp d T γ × (Fin d → CylinderLp d T γ)` transfers reflexivity immediately from `MeasureTheory.Lp.uniformConvexSpace` on scalar `CylinderLp`.
6. **`GomesRicciardi2026` (`final_version.tex` `L381` vs. `L425, L780–810`):**
   Informal Problem `problem_mfg` (`L381`) writes $u \in L^1([0,T]; W^{1,1}(\Omega))$, while the rigorous Definition `defmfg` (`L780–810`) and Main Theorem `thm:main` (`L420–432`) place $u \in BV(Q_T)$ with $\nabla_x u \in L^r(Q_T)$ on the cylinder. Formalization of `GomesRicciardi2026` should follow `defmfg` and `thm:main` on the cylinder.
