# Optimal transport, continuity equations, and variational MFG plan

Prepared for `TRANSPORT-PLAN` on branch `work/TRANSPORT-PLAN` (baseline commit
`1b310a17ad56f609854f9e194f24ce98c518a87e`, Lean `leanprover/lean4:v4.35.0`, Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`).

**Plan only:** no production Lean, challenges, vault notes, ledger entries, or bibliography files
were created or modified. Every Lean 4 declaration in Section 3 was elaborated with `sorry`
outside the repository (`~/.gemini/antigravity/brain/0ae2f498-b6e6-4cff-95ae-7ec0c03cf204/scratch/TransportPlanScratch.lean`)
against the pinned Mathlib `v4.35.0`, with real bodies for all supporting definitions and zero
new axioms or global typeclass instances. Proposed `Spec/` definitions are flagged explicitly for
owner approval.

---

## 1. What the registered papers need

### 1.1 Architectural summary across the paper registry

Inspecting `paper_registry/ROADMAP.md`, `paper_registry/analysis/*.md`, and the TeX sources under
`literature/papers/` yields a sharp division between **PDE/variational transport** (used directly
by every registered paper) and **metric Wasserstein / static Kantorovich theory** (foundational
infrastructure for `book/structure.toml` Parts IA–IB and future Part II chapters):

1. **No currently registered paper invokes static $W_p$, Kantorovich–Rubinstein duality, or the
   quadratic metric Benamou–Brenier theorem in its proof closure.** Every registered paper works
   directly with weak Eulerian continuity or Fokker–Planck equations in $(m, w)$ or $(m, D_p H)$.
2. **Gomes–Ricciardi (`GomesRicciardi2026`) uses a generalized dynamic Benamou–Brenier /
   Cardaliaguet–Graber density–flux variational principle** (`var2`, `def:M`) on a bounded smooth
   cylinder $Q_T = (0, T) \times \Omega$ with power-growth perspective integrand $m L(x, w/m)$,
   congestion potential $F(t, x, m)$, unnormalized initial density $m_0 \ge 0$, and prescribed
   lateral boundary inflow flux $j$, dualized via **Fenchel–Rockafellar duality** (`duality`,
   `dualityA`, `dualityB`) rather than static two-marginal Kantorovich coupling duality.
3. **Static $W_p$ on compact sets and $\mathbb{T}^d$, Kantorovich–Rubinstein duality, narrow
   compactness, and metric Benamou–Brenier** belong to Part IA `AnalysisBase/Transport` and
   Part IB `PDEBase/FokkerPlanck` (`book.md`, lines 39, 48, 88–89). They connect weak continuity
   equations to measure-valued trajectories $t \mapsto \mu_t \in \mathcal{P}(\mathbb{T}^d)$ and
   underpin upcoming Part II chapters (`FirstOrder` measure-valued solutions, `Potential`
   displacement convexity — cited in `GomesRicciardi2026` at line 371 via `gomes2018displacement` —
   and `NPlayer` empirical measures).

| Paper (`paper_registry/`) | Setting & mass regime | Transport / continuity / variational results used (with source lines) |
|---|---|---|
| `GomesRicciardi2026` (`final_version.tex`; `GomesRicciardi2026-graph.md`) | $Q_T = (0, T) \times \Omega$, smooth bounded $\Omega \subset \mathbb{R}^N$; $m_0 \ge 0$ unnormalized, inflow flux $j$ on $(0,T)\times\partial\Omega$ | System `mfg` (382–390); primal `var1` (463–473) & BV relaxation `var3` (1300–1313); dual Benamou–Brenier-type problem `var2` (478–506): weak inflow continuity eq `eq:fp`/`either` (481–492) + perspective action `def:M` (495–505); $L^1$ mass bound `stimamL1` (906–910); action coercivity `prop_regM` (913–962); distributional time slices `pro33`/`defmt` (974–996), subcylinder Green identity `generalformula` (1000–1066), terminal-pairing rewrite `remark35`/`eq:seconda` (1071–1093); Fenchel–Rockafellar primal–dual existence & uniqueness `duality`, `dualityA`, `dualityB` (1098–1288); dual energy inequality `cor:dual`/`dual_leq` (1799–1835); weak MFG equivalence `defmfg` (779–817), `teo:ex_mfg` (2047–2162), `reverse` (2164–2225); localized $[0, t]$ energy identity `lem81`/`gen_dual_eq` (2232–2273). |
| `FerreiraGomesUcer2025` (`FGU-monotone_revised.tex`; `FerreiraGomesUcer2025.md`) | Stationary $\mathbb{T}^d$; $m \ge 0$, $\int_{\mathbb{T}^d} m = 1$ | Discounted transport $m - \operatorname{div}(m D_p H) - 1 = 0$ (`smfg`, 247); weak stationary transport with $L^1$ flux against $\varphi \in C^\infty(\mathbb{T}^d)$ (`def:transport-strong`, 271; `def:strong`, 261), giving $\int_{\mathbb{T}^d} m = 1$ at $\varphi \equiv 1$ and extending by smooth density to $W^{1,\bar{\gamma}}(\mathbb{T}^d)$; monotone VI weak solution (`def:weak`, 286). |
| `GomesUcer2026` (`main.tex`; `GomesUcer2026-graph.md`, `TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md`) | $Q = (0, T) \times \mathbb{T}^d$; $m_0 \in C(\mathbb{T}^d; \mathbb{R}_0^+)$ unnormalized | First-order continuity eq $m_t - \operatorname{div}(m D_p H) = 0$ (`mfg`, 210); weak continuity eq against $\varphi \in C^1(\overline{Q})$ with $\varphi(T, \cdot) = 0$ (`def:transport-strong`, 268; `def.strong.sol`, 243); regularized transport tested against Sobolev functions vanishing at $T$ (`transport-strong-epsi`, 1565; `transport-against-u`, 1626; `basic-equality`, 1633); transport tested against BV differences (`lem:transport-tested-upsilon.minus.u`, 2743; `lem:upsilontest-wo-mintegr`, 3731); finite signed Radon measures on $\mathbb{T}^d$ and $\overline{Q}$ (`def.weak.sol`, 331; `ext:Radon`, 1205). |
| `FerreiraGomesTada2021` (`FGT_Jan2020.tex`; `TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md`) | $\Omega_T = (0, T) \times \mathbb{T}^d$; slice constraint $\int_{\mathbb{T}^d} m(t, x)\,dx = 1$ | Degenerate parabolic Fokker–Planck (`Highd1o`, 272); monotone operator domain $\hat{\mathcal{A}} \subset H^{2k}(\Omega_T)$ with unit-mass slices (`OP`, 262; `DOPWS1`, 374); weak Fokker–Planck sublimit with flux $J$ (`Pwsm1`, 2488; congestion `fr1`, 2714; density constraint `fr2`, 3251). |
| `GomesPimentelSanchezMorgado2015` (`cpde_final.tex`) & `2016` (`super-April2015.tex`) | $(0, T) \times \mathbb{T}^d$; $m_0 \ge \kappa_0 > 0$, $\int_{\mathbb{T}^d} m_0 = 1$ | Viscous Fokker–Planck $m_t - \operatorname{div}(D_p H\,m) = \Delta m$ (`eq:smfg`, 2015:292, 2016:425); backward/forward adjoint Fokker–Planck $\rho_t - \Delta \rho - \operatorname{div}(b\,\rho) = 0$ (`ADJ1` 2015:1962, `ADJw` 2015:2405; `ADJ2` 2016:1046); Lax–Hopf duality (`plb`, 2015:635); entropy/power dissipation (`ent-prod` 2015:1033, `em` 2015:1056; `emsupere` 2016:612). |
| `Evans2010Adjoint` (`Evans2010Adjoint.toml`) | $(0, T) \times \mathbb{T}^d$ | Linear adjoint transport / Fokker–Planck pairing with Hamilton–Jacobi solutions (Evans 2010, Section 2), isolating the non-Dirac regularized adjoint method used by GPS 2015/2016. |
| Representative MFG target (`plan.md` §14, lines 1074–1085) | Stationary $\mathbb{T}^d$; $m \ge 0$ continuous, $\int_{\mathbb{T}^d} m = 1$ | Weak stationary viscous Fokker–Planck $\int_{\mathbb{T}^d} m\,(-\nu \Delta \varphi + D_p H(x, Du)\cdot D\varphi)\,dx = 0$ for $\varphi \in C^2(\mathbb{T}^d)$, tested with $\varphi = u_1 - u_2$ for Lasry–Lions uniqueness. |

### 1.2 Detailed requirements for the Gomes–Ricciardi variational formulation

On `main`, `docs/GR_VARIATIONAL_PLAN.md` already plans the **pointwise and Banach-space convex
analysis toolkit** (Groups G1–G10 in `AnalysisBase/Convex` and `AnalysisBase/FunctionalAnalysis`:
`perspective`, `erealIntegral`, affine annihilator G1, power-growth conjugates G2–G4, perspective
convexity and lower semicontinuity G5, dominated integral convexity/continuity on $C(K, E)$ G6,
signed/vector Riesz representation G7 — since proved on `main` in
`AnalysisBase.FunctionalAnalysis.SignedRiesz` — Rockafellar integral conjugation and singular-part
exclusion G8, algebraic finite-action $L^q \times L^\beta$ bounds and strict integral convexity G9,
and weighted weak integral lower semicontinuity G10).

What remains for the **transport, continuity-equation, and variational MFG layers** planned here is:

1. **Weak inflow continuity equation (`eq:fp` / `either`, lines 481–492):** pairs
   $(m, w) \in L^1(Q_T) \times L^1(Q_T; \mathbb{R}^N)$ with $m \ge 0$ a.e. satisfying
   $$\int_0^T\!\!\int_\Omega \bigl(m\,\xi_t + w \cdot \nabla \xi\bigr)\,dx\,dt
     + \int_\Omega \xi(0, x)\,m_0(x)\,dx
     + \int_0^T\!\!\int_{\partial\Omega} j(t, x)\,\xi(t, x)\,d\mathcal{H}^{N-1}(x)\,dt = 0$$
   for all $\xi \in W^{1,\infty}(Q_T)$ with $\xi(T, \cdot) = 0$.
2. **A priori mass and coercivity bounds (`stimamL1` lines 906–910, `prop_regM` lines 913–962):**
   testing `either` with $\xi(t, x) = T - t$ bounds $\|m\|_{L^1(Q_T)}$ by $T \|m_0\|_{L^1(\Omega)}$
   plus the boundary inflow integral; combining `either` with `GR_VARIATIONAL_PLAN`'s
   `finite_action_memLp` upgrades $\mathcal{M}(m, w) < \infty$ (`def:M`, lines 495–505) to explicit
   bounds in $L^q(Q_T) \times L^\beta(Q_T)$ with $\beta = \frac{qr}{qr - q + 1} > 1$.
3. **Time-slice distributions and subcylinder Green formulas (`pro33` lines 974–996,
   `generalformula` lines 1000–1066, `remark35` / `eq:seconda` lines 1071–1093):** viewing
   $\boldsymbol{\rho} = (m, w) \in L^\theta(Q_T; \mathbb{R}^{N+1})$ ($\theta > 1$) as divergence-free
   on $Q_T$ defines normal-trace slices $m(t) \in (C^1(\overline{\Omega}))'$ for every
   $t \in [0, T]$, yields the `[t₁, t₂]` subcylinder identity, and rewrites the terminal term of
   $\mathcal{M}(m, w)$ as $\langle m(T), u_T \rangle$ when $u_T \in C^1(\overline{\Omega})$.
4. **Section 4 primal–dual theorem (`duality`, `dualityA`, `dualityB`, lines 1098–1288):**
   applying abstract Fenchel–Rockafellar (`AnalysisBase.Convex.FenchelRockafellar` on `main`) to
   $\mathbf{D} : C^1(\overline{Q}_T) \to C(\overline{Q}_T) \times C(\overline{Q}_T; \mathbb{R}^N)$,
   $\mathbf{D}v = (v_t, \nabla v)$, using `SignedRiesz` and `GR_VARIATIONAL_PLAN` G8 to force finite
   dual variables $(m, w)$ to be $L^1(Q_T)$ densities with zero singular part, bridging the $C^1$
   annihilator condition (lines 1212–1254) to `either` on $W^{1,\infty}(Q_T)$, and deducing
   uniqueness a.e. (`dualityB`) from convexity of the continuity-equation constraint plus
   `action_strict_integral`.

---

## 2. Existing declarations across Mathlib, `lean/`, siblings, and `TauCeti`

### 2.1 Pinned Mathlib `v4.35.0` (`.lake/packages/mathlib/Mathlib/`)

Confirmed by searching `.lake/packages/mathlib/Mathlib` for `Wasserstein`, `Kantorovich`,
`Coupling`, `ProbabilityMeasure`, `FiniteMeasure`, `LevyProkhorov`, `Tight`, and `Portmanteau`:

- **Absent from Mathlib `v4.35.0`:** zero declarations for Wasserstein distance, Kantorovich or
  Kantorovich–Rubinstein duality, two-marginal measure couplings (`MeasureTheory.lmarginal` in
  `MeasureTheory/Integral/Marginal.lean` is fiberwise Lebesgue integration on $\prod_i \alpha_i$,
  not a transport coupling), the continuity equation, or Benamou–Brenier.
- **Probability and finite measures (`MeasureTheory/Measure/ProbabilityMeasure.lean`,
  `FiniteMeasure.lean`, `FiniteMeasureProd.lean`):**
  - `MeasureTheory.ProbabilityMeasure`, `MeasureTheory.Measure.toProbabilityMeasure`,
    `MeasureTheory.ProbabilityMeasure.toFiniteMeasure`, `MeasureTheory.ProbabilityMeasure.map`,
    `MeasureTheory.ProbabilityMeasure.continuous_map`, `MeasureTheory.ProbabilityMeasure.prod`,
    `MeasureTheory.ProbabilityMeasure.t2Space`;
  - `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`,
    `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto`;
  - `MeasureTheory.FiniteMeasure`, `MeasureTheory.FiniteMeasure.normalize`,
    `MeasureTheory.FiniteMeasure.tendsto_normalize_iff_tendsto`.
- **Portmanteau, Lévy–Prokhorov metric, tightness, and Prokhorov compactness:**
  - `MeasureTheory/Measure/Portmanteau.lean`:
    `MeasureTheory.FiniteMeasure.tendsto_iff_forall_lintegral_tendsto`,
    `MeasureTheory.lintegral_le_liminf_of_tendsto`;
  - `MeasureTheory/Measure/LevyProkhorovMetric.lean`:
    `MeasureTheory.levyProkhorovEDist`, `MeasureTheory.levyProkhorovDist`,
    `MeasureTheory.LevyProkhorov.instPseudoMetricSpaceProbabilityMeasure`,
    `MeasureTheory.LevyProkhorov.instMetricSpaceProbabilityMeasure`,
    `MeasureTheory.LevyProkhorov.le_convergenceInDistribution`,
    `MeasureTheory.LevyProkhorov.eq_convergenceInDistribution`;
  - `MeasureTheory/Measure/Tight.lean` & `Prokhorov.lean`:
    `MeasureTheory.IsTightMeasureSet`, `instCompactSpaceProbabilityMeasure` (compactness of
    `ProbabilityMeasure X` when `[CompactSpace X]`),
    `MeasureTheory.isCompact_closure_of_isTightMeasureSet`,
    `MeasureTheory.isTightMeasureSet_of_isCompact_closure`.
- **Radon/signed measures (`MeasureTheory/Integral/RieszMarkovKakutani/Real.lean`,
  `MeasureTheory/VectorMeasure/`):**
  - `RealRMK.rieszMeasure`, `RealRMK.integral_rieszMeasure`;
  - `MeasureTheory.SignedMeasure`, `MeasureTheory.SignedMeasure.totalVariation`,
    `MeasureTheory.SignedMeasure.rnDeriv`, `MeasureTheory.SignedMeasure.singularPart`,
    `MeasureTheory.SignedMeasure.singularPart_add_withDensity_rnDeriv_eq`.

### 2.2 This project's `lean/`

- **Present on `work/TRANSPORT-PLAN` (`1b310a17`):**
  - Hybrid torus and cylinder calculus/Sobolev spaces:
    `AnalysisBase.Domains.{torusMeasure, IsPeriodic, torusQuotient, integral_lift, periodize}`
    (`Domains/TorusModel.lean`),
    `AnalysisBase.Domains.{torusSection, SmoothPeriodic, HasWeakDeriv}`
    (`Domains/TorusWeakDerivative.lean`),
    `AnalysisBase.Domains.TorusSmoothing`,
    `AnalysisBase.Sobolev.Torus` & `TorusDensity`,
    `AnalysisBase.Sobolev.Cylinder.{cylinderMeasure, C1PeriodicTest, CylinderW1p}`
    (`Sobolev/Cylinder.lean`), `CylinderTrace.lean`, `CylinderGreen.lean`;
  - Convex analysis foundations:
    `AnalysisBase.Convex.{IsProper, conjugate, subdifferential, infConvolution}`
    (`Spec/Convex/Basic.lean`), `Convex/{Duality, Subgradient, WeakLowerSemicontinuity}.lean`;
  - Paper-level stationary transport specification:
    `Papers.FerreiraGomesUcer2025.Spec.Solutions.IsStrongSolutionTransport`.
  - **No `AnalysisBase/Transport/`, `PDEBase/FokkerPlanck/`, or `MFG/Potential/` modules exist yet.**
- **Landed on `main` after `work/TRANSPORT-PLAN` branched (noted for downstream coordination):**
  - `AnalysisBase.Convex.FenchelRockafellar.{fenchel_rockafellar, weak_duality}`;
  - `AnalysisBase.FunctionalAnalysis.SignedRiesz` (signed and finite-coordinate Riesz–Markov–Kakutani
    on compact metric spaces, discharging Group G7 of `docs/GR_VARIATIONAL_PLAN.md`).

### 2.3 Read-only sibling repositories

Searched across `LpSpaces`, `stationary MFG` (`StationaryMFG`), `WeakStrongUniqueness`
(`WeakStrongMFG`), `LeanForMFG`, `DeGiorgi`, and `priceMajidMelihKhaled`:

- **Zero declarations** for Wasserstein distances, couplings, Kantorovich duality, or metric
  Benamou–Brenier in any sibling repository.
- **Weak transport and Fokker–Planck predicates on coordinate space `Fin d → ℝ`:**
  - `StationaryMFG/Solutions/Strong.lean`: `mDpH_Integrable` (`:175`),
    `IsStrongSolution_Transport` (`:205`);
  - `StationaryMFG/Periodic/DensityApprox.lean`:
    `integralIdentity_extend_to_W1gamma_via_smooth_density` (`:367`);
  - `WeakStrongMFG/Stationary/Defs.lean`: `IsStrongSolution_S` (`:74`), `IsWeakSolution_S` (`:138`);
  - `WeakStrongMFG/TimeDependent/Defs.lean`: `SmoothPeriodicST` (`:199`),
    `IsStrongSolution_T` (`:325`), `IsWeakSolution_T` (`:429`);
  - `WeakStrongMFG/Quadratic/Defs.lean`: `IsWeakSolution_Qlog` (`:265`),
    `IsStrongSolution_Qlog` (`:271`).

### 2.4 `TauCeti` (pinned Lake dependency on `main` per `plan.md` §14)

Under `plan.md` §14 ("Dependencies and vendoring", decided 8 November 2026), `TauCeti` is a pinned
Lake dependency on `main`, never ported, and imported only by `Spec/` and `Interface/` (and paper
challenges). Inspecting the pinned `TauCeti v4.35.0` tree
(`TauCeti/MeasureTheory/OptimalTransport/`, 150 Lean files) vs `TauCeti v4.36.0-rc2` shows:

- **Already proved in pinned `TauCeti v4.35.0`:**
  - Couplings (`Coupling.lean`): `TauCeti.IsCoupling`, `TauCeti.Coupling`,
    `MeasureTheory.Measure.diagonalCoupling`, `TauCeti.exists_isCoupling_iff`;
  - Primal transport & attainment (`Cost/Basic.lean`, `Existence/Basic.lean`):
    `TauCeti.transportCost`, `TauCeti.IsOptimalCoupling`;
  - Wasserstein metric, moments, compactness, completeness, narrow equivalence
    (`Wasserstein/{Basic, Space, Compactness, WeakConvergence, Complete, Separable}.lean`):
    `TauCeti.wassersteinEDist`, `TauCeti.HasFiniteMoment`, `TauCeti.WassersteinSpace`,
    `TauCeti.wassersteinEDist_triangle`, `TauCeti.wassersteinEDist_mono_exponent`,
    `TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist`, `TauCeti.wassersteinEDist_eq_zero_iff`,
    `TauCeti.WassersteinSpace.isCompact_closure_iff_isTightMeasureSet_and_exists_setLIntegral_edist_rpow_le`;
  - Kantorovich & Kantorovich–Rubinstein duality (`Duality/{Basic, Compact, Attainment}.lean`,
    `Wasserstein/{Duality, KantorovichRubinstein}.lean`):
    `TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one`,
    `TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace`,
    `TauCeti.wassersteinEDist_one_eq_iSup`;
  - Brenier's theorem (`Brenier.lean`), superposition (`Wasserstein/Superposition.lean`), and
    whole-space Euclidean continuity equation (`ContinuityEquation/{Basic, MapInterpolation}.lean`):
    `TauCeti.IsContinuityEquation`, `TauCeti.isContinuityEquation_map`,
    `TauCeti.exists_isContinuityEquation_map`.
- **Absent in `TauCeti v4.35.0`, already present in `TauCeti v4.36.0-rc2`:**
  - `ContinuityEquation/BenamouBrenier.lean`
    (`TauCeti.IsContinuityEquation.wassersteinEDist_rpow_le`,
    `TauCeti.isLeast_lintegral_isContinuityEquation`,
    `TauCeti.wassersteinEDist_rpow_eq_sInf_lintegral_isContinuityEquation`),
  - `ContinuityEquation/{Endpoint, PlanInterpolation, Subsolution, TestFunction}.lean`,
  - `Wasserstein/Geodesic/DisplacementInterpolation.lean`,
  - `Wasserstein/InternalEnergy/DisplacementConvexity.lean`.
  Consequently, **Euclidean Benamou–Brenier should not be proved from scratch at `v4.35.0`**: it
  arrives via `Interface/` at the `v4.36.0` Mathlib + TauCeti upgrade (`plan.md` §12, §14).
- **Still genuinely Lean4MFG-specific (absent from both `TauCeti v4.35.0` and `v4.36.0-rc2`):**
  1. Euclidean-metric ($\ell^2$) Wasserstein space on the torus $\mathbb{T}^d$ and its bridge to
     periodic Euclidean calculus on `EuclideanSpace ℝ (Fin d)`;
  2. Weak continuity and viscous/adjoint Fokker–Planck equations on $\mathbb{T}^d$ and
     $(0, T) \times \mathbb{T}^d$ (matching `torusMeasure` and `cylinderMeasure`);
  3. Bounded-domain inflow continuity equation on $(0, T) \times \Omega$, time-slice Green
     identities, and the Gomes–Ricciardi Fenchel–Rockafellar primal–dual formulation;
  4. Periodic dynamic Benamou–Brenier on $\mathbb{T}^d$.

### 2.5 Critical metric trap on the torus: $\ell^\infty$ vs $\ell^2$

In Mathlib, `UnitAddTorus (Fin d)` is `Fin d → UnitAddCircle`, so its default `MetricSpace`
instance uses the **$\ell^\infty$ product metric**
$\max_{i} d_{\mathbb{R}/\mathbb{Z}}(x_i, y_i) = \min_{k \in \mathbb{Z}^d} \|\tilde{x} - \tilde{y} - k\|_\infty$.
By contrast, all calculus and PDE in Lean4MFG use `EuclideanSpace ℝ (Fin d)` (`WithLp 2`), whose
norm is $\ell^2$. For $d \ge 2$, instantiating `wassersteinEDist` directly on
`UnitAddTorus (Fin d)` would dualize $W_1$ against functions with $\|\nabla \varphi\|_1 \le 1$
rather than Euclidean $1$-Lipschitz functions ($\|\nabla \varphi\|_2 \le 1$), and would make the
Euclidean kinetic Benamou–Brenier formula **false**.

Because $\min_{k \in \mathbb{Z}^d} \sum_{i=1}^d |\tilde{x}_i - \tilde{y}_i - k_i|^2
= \sum_{i=1}^d \min_{k_i \in \mathbb{Z}} |\tilde{x}_i - \tilde{y}_i - k_i|^2$, the type
`EuclideanTorus d := WithLp 2 (Fin d → UnitAddCircle)` carries the **exact flat Riemannian
($\ell^2$) quotient metric** on $\mathbb{R}^d / \mathbb{Z}^d$. Empirically checked against pinned
Mathlib `v4.35.0`, `WithLp 2 (Fin d → UnitAddCircle)` already synthesizes `MetricSpace`,
`NormedAddCommGroup`, `SecondCountableTopology`, `MeasurableSpace`, and `BorelSpace`; only
`CompactSpace` needs the one-line transfer `(PiLp.homeomorph 2 _).symm.compactSpace`. Pushing
`ProbabilityMeasure (UnitAddTorus (Fin d))` forward along `(PiLp.homeomorph 2 _).symm` keeps
`UnitAddTorus (Fin d)` as the single measure carrier across the library while giving `W_p` the
exact Euclidean torus geometry.

---

## 3. Proposed exact Lean 4 statements for the first useful groups

### 3.1 Setting and definitions requiring owner approval

Following `plan.md` §14:

- **Compact sets and general compact spaces (Group 1):** stated for any compact metric Borel space
  `(X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]`, which covers
  every compact subset `K : Set (EuclideanSpace ℝ (Fin d))` via its subtype `↥K` as well as
  `EuclideanTorus d`.
- **Torus (Group 2) and periodic cylinder (Group 3 preview):** stated on
  `ProbabilityMeasure (UnitAddTorus (Fin d))`, `torusMeasure d`, `cylinderMeasure d T`, and
  periodic lifts on `EuclideanSpace ℝ (Fin d)`, matching `AnalysisBase.Domains.TorusModel` and
  `AnalysisBase.Sobolev.Cylinder`.

**Definitions proposed for owner review:**

1. `IsCoupling` and `wassersteinEDist` (`AnalysisBase/Spec/Transport/Basic.lean`): identical in
   argument order and body to `TauCeti.IsCoupling` and `TauCeti.wassersteinEDist`. On `main` (where
   `TauCeti` is pinned), the owner may either re-export `TauCeti.IsCoupling` and
   `TauCeti.wassersteinEDist` directly via `abbrev`, or approve these pure-Mathlib `Spec/` bodies
   and bridge them in `Interface/Transport`.
2. `wassersteinDist` (`AnalysisBase/Spec/Transport/Basic.lean`): real-valued wrapper
   `(wassersteinEDist p (μ : Measure X) (ν : Measure X)).toReal` on `ProbabilityMeasure X`, paired
   with an explicit finiteness theorem `wassersteinEDist < ⊤` on compact spaces so `toReal` never
   hides `⊤`.
3. `torusWassersteinDist` (`AnalysisBase/Spec/Transport/Torus.lean`): Euclidean-metric $W_p$ on
   `ProbabilityMeasure (UnitAddTorus (Fin d))` via pushforward to
   `EuclideanTorus d := WithLp 2 (Fin d → UnitAddCircle)` along `(PiLp.homeomorph 2 _).symm`.
4. `IsCylinderWeakContinuity` (previewed for Group 3, `PDEBase/Spec/FokkerPlanck/Continuity.lean`):
   bundles `Integrable m₀`, `Integrable m`, and `Integrable w` explicitly so no Bochner integral in
   the weak identity can hold vacuously by junk-zero totalization.

### 3.2 Readable mathematical statements

- **G1.1 (`exists_isCoupling_and_eLpNorm_eq_wassersteinEDist`):** For $\mu, \nu \in \mathcal{P}(X)$
  on a compact metric Borel space $X$ and $1 \le p < \infty$, $W_p(\mu, \nu) < \infty$ and there
  exists a coupling $\pi \in \Pi(\mu, \nu)$ attaining $\|d\|_{L^p(\pi)} = W_p(\mu, \nu)$.
- **G1.2 (`wassersteinDist_metric`):** For $1 \le p < \infty$ on a compact metric Borel space $X$,
  $W_p$ on $\mathcal{P}(X)$ is nonnegative, symmetric, satisfies the triangle inequality, and
  satisfies $W_p(\mu, \nu) = 0 \iff \mu = \nu$.
- **G1.3 (`wassersteinDist_mono_exponent`):** For $1 \le p \le q < \infty$ on a compact metric
  Borel space $X$, $W_p(\mu, \nu) \le W_q(\mu, \nu)$.
- **G1.4 (`wassersteinDist_tendsto_iff`):** For $1 \le p < \infty$ on a compact metric Borel space
  $X$, $W_p(\mu_i, \mu) \to 0$ along a filter iff $\mu_i \to \mu$ narrowly in $\mathcal{P}(X)$.
- **G1.5 (`kantorovich_duality_compact`):** For $\mu \in \mathcal{P}(X)$, $\nu \in \mathcal{P}(Y)$
  on compact metric Borel spaces and continuous $c : X \times Y \to [0, \infty)$,
  $\inf_{\pi \in \Pi(\mu, \nu)} \int c\,d\pi = \sup_{\varphi \oplus \psi \le c} (\int \varphi\,d\mu + \int \psi\,d\nu)$
  over continuous $(\varphi, \psi) \in C(X) \times C(Y)$.
- **G1.6 (`kantorovich_rubinstein_compact`):** On a compact metric Borel space $X$, every
  $1$-Lipschitz $f : X \to \mathbb{R}$ is $\mu$- and $\nu$-integrable, and
  $W_1(\mu, \nu) = \sup_{\operatorname{Lip}(f) \le 1} (\int_X f\,d\mu - \int_X f\,d\nu)$.
- **G2.1 (`compactSpace_and_dist_sq_euclideanTorus`):** `EuclideanTorus d` is compact, and
  $d([x], [y]) = \min_{k \in \mathbb{Z}^d} \|x - y - k\|_2$.
- **G2.2 (`isPeriodic_lipschitzWith_iff`):** A $\mathbb{Z}^d$-periodic function on
  `EuclideanSpace ℝ (Fin d)` is $K$-Lipschitz in the Euclidean norm iff it descends to a
  $K$-Lipschitz function on `EuclideanTorus d`.
- **G2.3 (`torusWassersteinDist_metric_and_tendsto`):** For $1 \le p < \infty$,
  `torusWassersteinDist p` is a metric on $\mathcal{P}(\mathbb{T}^d)$ metrizing narrow convergence.
- **G2.4 (`torusWassersteinDist_one_eq_iSup_periodic`):** On $\mathbb{T}^d$,
  $W_1(\mu, \nu) = \sup \{\int_{\mathbb{T}^d} g\,d\mu - \int_{\mathbb{T}^d} g\,d\nu \mid g : \mathbb{R}^d \to \mathbb{R}\text{ }\mathbb{Z}^d\text{-periodic, }\operatorname{Lip}_{\ell^2}(g) \le 1\}$.
- **G2.5 (`torusWassersteinDist_translate`):** Translation invariance
  $W_p((\tau_a)_\# \mu, (\tau_a)_\# \nu) = W_p(\mu, \nu)$ on $\mathbb{T}^d$.
- **G3.1 (`torusWassersteinDist_one_le_flux_integral`, Group 3 preview):** If slice laws
  $\mu_s, \mu_t \in \mathcal{P}(\mathbb{T}^d)$ satisfy the weak spatial flux identity on
  $(s, t) \times \mathbb{T}^d$ with integrable flux $w$, then
  $W_1(\mu_t, \mu_s) \le \int_s^t \int_{\mathbb{T}^d} \|w(\tau, x)\|_2\,dx\,d\tau$.

### 3.3 Compiled Lean 4 listing (verified with `lake env lean` against Mathlib `v4.35.0`)

All 12 theorem statements below (all 6 of Group 1, all 5 of Group 2, plus preview theorem G3.1)
compiled cleanly with exit code `0` and zero linter warnings (aside from expected `sorry` warnings)
in `~/.gemini/antigravity/brain/0ae2f498-b6e6-4cff-95ae-7ec0c03cf204/scratch/TransportPlanScratch.lean`:

```lean
import Mathlib

set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace TransportPlanScratch

noncomputable section

/-- `IsCoupling π μ ν` states that `π` is a transport plan on `X × Y` with first marginal `μ`
and second marginal `ν`. Mirrors `TauCeti.IsCoupling` verbatim. -/
structure IsCoupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (π : Measure (X × Y)) (μ : Measure X) (ν : Measure Y) : Prop where
  /-- The first marginal of `π` equals `μ`. -/
  fst_eq : π.fst = μ
  /-- The second marginal of `π` equals `ν`. -/
  snd_eq : π.snd = ν

/-- Extended `p`-Wasserstein distance between measures on an extended metric space `X`, defined
as the infimum of `‖(x, y) ↦ edist x y‖_{L^p(π)}` over couplings `π` of `μ` and `ν`. Mirrors
`TauCeti.wassersteinEDist` verbatim. -/
def wassersteinEDist {X : Type*} [MeasurableSpace X] [EDist X]
    (p : ℝ≥0∞) (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν),
    eLpNorm (fun z : X × X => edist z.1 z.2) p π

/-- Real-valued `p`-Wasserstein distance on bundled probability measures `ProbabilityMeasure X`. -/
def wassersteinDist {X : Type*} [MeasurableSpace X] [EDist X]
    (p : ℝ≥0∞) (μ ν : ProbabilityMeasure X) : ℝ :=
  (wassersteinEDist p (μ : Measure X) (ν : Measure X)).toReal

/-- **G1.1 (Optimal coupling attainment on compact spaces).** -/
theorem exists_isCoupling_and_eLpNorm_eq_wassersteinEDist
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp_top : p ≠ ⊤)
    (μ ν : ProbabilityMeasure X) :
    wassersteinEDist p (μ : Measure X) (ν : Measure X) < ⊤ ∧
      ∃ π : Measure (X × X),
        IsCoupling π (μ : Measure X) (ν : Measure X) ∧
        eLpNorm (fun z : X × X => edist z.1 z.2) p π =
          wassersteinEDist p (μ : Measure X) (ν : Measure X) := by
  sorry

/-- **G1.2 (Metric axioms for `W_p` on compact spaces).** -/
theorem wassersteinDist_metric
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp_top : p ≠ ⊤) :
    (∀ μ ν : ProbabilityMeasure X, 0 ≤ wassersteinDist p μ ν) ∧
    (∀ μ ν : ProbabilityMeasure X, wassersteinDist p μ ν = wassersteinDist p ν μ) ∧
    (∀ μ ν ρ : ProbabilityMeasure X,
      wassersteinDist p μ ρ ≤ wassersteinDist p μ ν + wassersteinDist p ν ρ) ∧
    (∀ μ ν : ProbabilityMeasure X, wassersteinDist p μ ν = 0 ↔ μ = ν) := by
  sorry

/-- **G1.3 (Exponent monotonicity).** -/
theorem wassersteinDist_mono_exponent
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {p q : ℝ≥0∞} (hp₁ : 1 ≤ p) (hpq : p ≤ q) (hq_top : q ≠ ⊤)
    (μ ν : ProbabilityMeasure X) :
    wassersteinDist p μ ν ≤ wassersteinDist q μ ν := by
  sorry

/-- **G1.4 (`W_p` metrizes narrow convergence on compact spaces).** -/
theorem wassersteinDist_tendsto_iff
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp_top : p ≠ ⊤)
    {ι : Type*} {l : Filter ι} (μs : ι → ProbabilityMeasure X) (μ : ProbabilityMeasure X) :
    Tendsto (fun i => wassersteinDist p (μs i) μ) l (𝓝 0) ↔ Tendsto μs l (𝓝 μ) := by
  sorry

/-- **G1.5 (Kantorovich duality on compact spaces).** -/
theorem kantorovich_duality_compact
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : C(X × Y, ℝ)) (hc : ∀ z : X × Y, 0 ≤ c z) :
    (⨅ (π : Measure (X × Y)) (_ : IsCoupling π (μ : Measure X) (ν : Measure Y)),
        ∫ z, c z ∂π) =
      ⨆ (p : {p : C(X, ℝ) × C(Y, ℝ) // ∀ x y, p.1 x + p.2 y ≤ c (x, y)}),
        ((∫ x, p.val.1 x ∂(μ : Measure X)) + (∫ y, p.val.2 y ∂(ν : Measure Y))) := by
  sorry

/-- **G1.6 (Kantorovich–Rubinstein duality on compact spaces).** -/
theorem kantorovich_rubinstein_compact
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : ProbabilityMeasure X) :
    (∀ f : X → ℝ, LipschitzWith 1 f →
      Integrable f (μ : Measure X) ∧ Integrable f (ν : Measure X) ∧
        ∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X) ≤ wassersteinDist 1 μ ν) ∧
    wassersteinDist 1 μ ν =
      ⨆ (f : {f : X → ℝ // LipschitzWith 1 f}),
        (∫ x, f.val x ∂(μ : Measure X) - ∫ x, f.val x ∂(ν : Measure X)) := by
  sorry

/-- The `d`-torus equipped with the Euclidean (`ℓ^2`) product metric. -/
abbrev EuclideanTorus (d : ℕ) : Type := WithLp 2 (Fin d → UnitAddCircle)

/-- Integer-lattice periodicity on `EuclideanSpace ℝ (Fin d)`. -/
def IsPeriodic {d : ℕ} {E : Type*} (f : EuclideanSpace ℝ (Fin d) → E) : Prop :=
  ∀ (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)),
    f (x + WithLp.toLp 2 (fun i => (k i : ℝ))) = f x

/-- Quotient projection from `EuclideanSpace ℝ (Fin d)` onto `EuclideanTorus d`. -/
def euclideanTorusQuotient (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanTorus d :=
  WithLp.toLp 2 (fun i => (x i : UnitAddCircle))

/-- Pushforward of a probability measure on `UnitAddTorus (Fin d)` to `EuclideanTorus d`. -/
def toEuclideanTorusMeasure {d : ℕ} (μ : ProbabilityMeasure (UnitAddTorus (Fin d))) :
    ProbabilityMeasure (EuclideanTorus d) :=
  μ.map (PiLp.homeomorph 2 (fun _ : Fin d => UnitAddCircle)).symm

/-- Proposed `Spec/Transport` definition (requires owner approval): Euclidean-metric `W_p` on
`ProbabilityMeasure (UnitAddTorus (Fin d))`. -/
def torusWassersteinDist {d : ℕ} (p : ℝ≥0∞)
    (μ ν : ProbabilityMeasure (UnitAddTorus (Fin d))) : ℝ :=
  wassersteinDist p (toEuclideanTorusMeasure μ) (toEuclideanTorusMeasure ν)

/-- **G2.1 (Compactness and quotient-distance formula for `EuclideanTorus d`).** -/
theorem compactSpace_and_dist_sq_euclideanTorus (d : ℕ) :
    CompactSpace (EuclideanTorus d) ∧
      ∀ x y : EuclideanSpace ℝ (Fin d),
        ∃ k : Fin d → ℤ,
          dist (euclideanTorusQuotient d x) (euclideanTorusQuotient d y) =
            ‖x - y - WithLp.toLp 2 (fun i => (k i : ℝ))‖ ∧
          ∀ m : Fin d → ℤ,
            dist (euclideanTorusQuotient d x) (euclideanTorusQuotient d y) ≤
              ‖x - y - WithLp.toLp 2 (fun i => (m i : ℝ))‖ := by
  sorry

/-- **G2.2 (Periodic Euclidean Lipschitz bridge).** -/
theorem isPeriodic_lipschitzWith_iff {d : ℕ} (K : ℝ≥0) :
    (∀ f : EuclideanTorus d → ℝ,
      LipschitzWith K f ↔ LipschitzWith K (f ∘ euclideanTorusQuotient d)) ∧
    (∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
      IsPeriodic g → LipschitzWith K g →
        ∃! f : EuclideanTorus d → ℝ, LipschitzWith K f ∧ g = f ∘ euclideanTorusQuotient d) := by
  sorry

/-- **G2.3 (Metric axioms and narrow convergence for `torusWassersteinDist`).** -/
theorem torusWassersteinDist_metric_and_tendsto {d : ℕ} {p : ℝ≥0∞}
    (hp₁ : 1 ≤ p) (hp_top : p ≠ ⊤) :
    (∀ μ ν : ProbabilityMeasure (UnitAddTorus (Fin d)),
      torusWassersteinDist p μ ν = 0 ↔ μ = ν) ∧
    (∀ μ ν ρ : ProbabilityMeasure (UnitAddTorus (Fin d)),
      torusWassersteinDist p μ ρ ≤
        torusWassersteinDist p μ ν + torusWassersteinDist p ν ρ) ∧
    (∀ {ι : Type*} {l : Filter ι}
      (μs : ι → ProbabilityMeasure (UnitAddTorus (Fin d)))
      (μ : ProbabilityMeasure (UnitAddTorus (Fin d))),
        Tendsto (fun i => torusWassersteinDist p (μs i) μ) l (𝓝 0) ↔
          Tendsto μs l (𝓝 μ)) := by
  sorry

/-- Measurable Euclidean cell section matching `AnalysisBase.Domains.torusSection`. -/
def torusSection (d : ℕ) (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) x).val)

/-- **G2.4 (Periodic Kantorovich–Rubinstein duality on `𝕋^d`).** -/
theorem torusWassersteinDist_one_eq_iSup_periodic {d : ℕ}
    (μ ν : ProbabilityMeasure (UnitAddTorus (Fin d))) :
    torusWassersteinDist 1 μ ν =
      ⨆ (g : {g : EuclideanSpace ℝ (Fin d) → ℝ // IsPeriodic g ∧ LipschitzWith 1 g}),
        ((∫ x, g.val (torusSection d x) ∂(μ : Measure (UnitAddTorus (Fin d)))) -
          (∫ x, g.val (torusSection d x) ∂(ν : Measure (UnitAddTorus (Fin d))))) := by
  sorry

/-- **G2.5 (Translation invariance of `torusWassersteinDist`).** -/
theorem torusWassersteinDist_translate {d : ℕ} {p : ℝ≥0∞}
    (a : UnitAddTorus (Fin d)) (μ ν : ProbabilityMeasure (UnitAddTorus (Fin d))) :
    torusWassersteinDist p
      (μ.map (fun x => x + a))
      (ν.map (fun x => x + a)) =
    torusWassersteinDist p μ ν := by
  sorry

/-- Normalized Haar measure on `UnitAddTorus (Fin d)` (`AnalysisBase.Domains.torusMeasure`). -/
abbrev torusMeasure (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi (fun _ => AddCircle.haarAddCircle)

/-- Open-time cylinder measure on `(0, T) × 𝕋^d` (`AnalysisBase.Sobolev.Cylinder`). -/
def cylinderMeasure (d : ℕ) (T : ℝ) : Measure (ℝ × UnitAddTorus (Fin d)) :=
  (volume.restrict (Ioo 0 T)).prod (torusMeasure d)

/-- Proposed `PDEBase.Spec.FokkerPlanck` predicate (requires owner approval): weak density–flux
solution `(m, w)` of `∂_t m + div w = 0` on `(0, T) × 𝕋^d` with initial density `m₀`. -/
def IsCylinderWeakContinuity {d : ℕ} (T : ℝ)
    (m₀ : UnitAddTorus (Fin d) → ℝ)
    (m : ℝ × UnitAddTorus (Fin d) → ℝ)
    (w : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  Integrable m₀ (torusMeasure d) ∧
  Integrable m (cylinderMeasure d T) ∧
  Integrable w (cylinderMeasure d T) ∧
  ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ 1 φ →
    (∀ t, IsPeriodic (fun x => φ (t, x))) →
    (∀ x, φ (T, x) = 0) →
      (∫ z, (m z * fderiv ℝ φ (z.1, torusSection d z.2) (1, 0) +
          inner ℝ (w z)
            (WithLp.toLp 2 (fun i =>
              fderiv ℝ φ (z.1, torusSection d z.2) (0, EuclideanSpace.single i 1))))
        ∂cylinderMeasure d T) +
      (∫ x, m₀ x * φ (0, torusSection d x) ∂torusMeasure d) = 0

/-- **G3.1 (`W_1` drift bound for periodic weak continuity solutions).** -/
theorem torusWassersteinDist_one_le_flux_integral {d : ℕ} {s t : ℝ} (hst : s ≤ t)
    (μs μt : ProbabilityMeasure (UnitAddTorus (Fin d)))
    (m : ℝ × UnitAddTorus (Fin d) → ℝ)
    (w : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (hm : Integrable m ((volume.restrict (Ioo s t)).prod (torusMeasure d)))
    (hw : Integrable w ((volume.restrict (Ioo s t)).prod (torusMeasure d)))
    (hsub : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ φ → IsPeriodic φ →
        (∫ x, φ (torusSection d x) ∂(μt : Measure (UnitAddTorus (Fin d)))) -
        (∫ x, φ (torusSection d x) ∂(μs : Measure (UnitAddTorus (Fin d)))) =
        ∫ z, inner ℝ (w z)
          (WithLp.toLp 2 (fun i =>
            fderiv ℝ φ (torusSection d z.2) (EuclideanSpace.single i 1)))
          ∂((volume.restrict (Ioo s t)).prod (torusMeasure d))) :
    torusWassersteinDist 1 μt μs ≤
      ∫ z, ‖w z‖ ∂((volume.restrict (Ioo s t)).prod (torusMeasure d)) := by
  sorry

end

end TransportPlanScratch
```

---

## 4. Deliverable groups (2–6 results each, smallest useful first)

Every chapter below comes verbatim from `book/structure.toml`:

- Part `IA` (`AnalysisBase`): folder `Transport` (*"Probability measures and optimal transport"*);
- Part `IB` (`PDEBase`): folder `FokkerPlanck` (*"Transport and Fokker–Planck equations"*);
- Part `II` (`MFG`): folder `Potential` (*"Potential games and variational structure"*).

### Group 1 — Compact-metric couplings, $W_p$, and Kantorovich duality (`AnalysisBase/Transport`, 6 results)

- **Why first:** thin `Interface/Transport` wrappers over already-proved `TauCeti v4.35.0`
  declarations; establishes the canonical `Spec/Transport` layer for compact sets
  $K \subseteq \mathbb{R}^d$ and unblocks Group 2.
- **Results (compiled above as G1.1–G1.6):**
  1. `exists_isCoupling_and_eLpNorm_eq_wassersteinEDist` — finiteness and optimal-plan attainment
     for $1 \le p < \infty$.
  2. `wassersteinDist_metric` — nonnegativity, symmetry, triangle inequality, and identity of
     indiscernibles on `ProbabilityMeasure X`.
  3. `wassersteinDist_mono_exponent` — $W_p(\mu, \nu) \le W_q(\mu, \nu)$ for $1 \le p \le q < \infty$.
  4. `wassersteinDist_tendsto_iff` — $W_p$ metrizes narrow convergence (hence $W_p$ compactness via
     Mathlib's `instCompactSpaceProbabilityMeasure`).
  5. `kantorovich_duality_compact` — continuous-potential Kantorovich duality on $X \times Y$.
  6. `kantorovich_rubinstein_compact` — $1$-Lipschitz Kantorovich–Rubinstein duality on $X$.

### Group 2 — Euclidean-metric torus $W_p$ and periodic Lipschitz bridge (`AnalysisBase/Transport`, 5 results)

- **Why second:** resolves the $\ell^\infty$-vs-$\ell^2$ metric mismatch on `UnitAddTorus (Fin d)`
  and connects `W_1` directly to periodic Euclidean calculus.
- **Results (compiled above as G2.1–G2.5):**
  1. `compactSpace_and_dist_sq_euclideanTorus` — compactness of `EuclideanTorus d` and minimal
     lattice-shift formula $d([x], [y]) = \min_{k \in \mathbb{Z}^d} \|x - y - k\|_2$.
  2. `isPeriodic_lipschitzWith_iff` — equivalence between `LipschitzWith K` on `EuclideanTorus d`
     and `IsPeriodic g ∧ LipschitzWith K g` on `EuclideanSpace ℝ (Fin d)`.
  3. `torusWassersteinDist_metric_and_tendsto` — metric axioms and narrow-topology equivalence on
     `ProbabilityMeasure (UnitAddTorus (Fin d))`.
  4. `torusWassersteinDist_one_eq_iSup_periodic` — periodic Euclidean $1$-Lipschitz
     Kantorovich–Rubinstein formula on $\mathbb{T}^d$.
  5. `torusWassersteinDist_translate` — translation invariance on $\mathbb{T}^d$.

### Group 3 — Periodic stationary and cylinder weak continuity equations (`PDEBase/FokkerPlanck`, 5 results)

- **Papers served:** `FerreiraGomesUcer2025`, `GomesUcer2026`,
  `FerreiraGomesTada2021`.
- **Results:**
  1. `stationary_transport_mass_and_sobolev_test` — testing discounted stationary weak transport
     $m - \operatorname{div} J - 1 = 0$ with $\varphi \equiv 1$ gives $\int_{\mathbb{T}^d} m = 1$,
     and smooth tests extend to $W^{1,\bar{\gamma}}(\mathbb{T}^d)$ when $J \in L^{\bar{\gamma}'}$
     (`FerreiraGomesUcer2025` `def:transport-strong`, line 271).
  2. `cylinder_continuity_convex` — convexity of weak solutions $(m, w)$ of `IsCylinderWeakContinuity`
     with $m \ge 0$ a.e.
  3. `cylinder_continuity_extend_sobolev` — extension of `IsCylinderWeakContinuity` from $C^1$
     periodic tests vanishing at $T$ to `CylinderW1p` tests with zero trace at $T$ when
     $(m, w) \in L^{r'}(Q_T)$ (`GomesUcer2026` line 1565; uses `Sobolev/CylinderTrace`).
  4. `cylinder_continuity_mass_conservation` — $\int_{\mathbb{T}^d} m(t, x)\,dx = \int_{\mathbb{T}^d} m_0$
     for a.e. $t \in (0, T)$.
  5. `torusWassersteinDist_one_le_flux_integral` (compiled above as G3.1) — $W_1(\mu_t, \mu_s) \le
     \int_s^t \|w(\tau, \cdot)\|_{L^1(\mathbb{T}^d)}\,d\tau$ via periodic mollification
     (`Domains/TorusSmoothing`) and G2.4.

### Group 4 — Inflow continuity equation and Green time-slices on $(0, T) \times \Omega$ (`PDEBase/FokkerPlanck`, 5 results)

- **Papers served:** `GomesRicciardi2026` (`eq:fp`, `either`, `stimamL1`, `prop_regM`, `pro33`,
  `generalformula`, `remark35`).
- **Results:**
  1. `inflow_continuity_convex` — convexity of nonnegative density–flux pairs $(m, w) \in L^1(Q_T)$
     satisfying `either` (lines 489–492).
  2. `inflow_continuity_l1_mass_bound` (`stimamL1`, lines 906–910) — testing with $\xi(t, x) = T - t$
     yields $\|m\|_{L^1(Q_T)} \le T \|m_0\|_{L^1(\Omega)} + \int_0^T\!\!\int_{\partial\Omega} (T - t)|j|$.
  3. `inflow_continuity_c1_iff_lipschitz` (lines 1212–1254) — for $(m, w) \in L^1(Q_T)$, vanishing
     against $\{\varphi \in C^1(\overline{Q}_T) \mid \varphi(T, \cdot) = 0\}$ is equivalent to
     `either` against Lipschitz/$W^{1,\infty}(Q_T)$ tests vanishing at $T$.
  4. `inflow_continuity_action_coercivity` (`prop_regM`, lines 913–962) — combines `either` with
     `GR_VARIATIONAL_PLAN`'s `finite_action_memLp` to bound $\|m\|_{L^q(Q_T)}$ and
     $\|w\|_{L^\beta(Q_T)}$ ($\beta = \frac{qr}{qr - q + 1}$) from $\mathcal{M}(m, w) < \infty$.
  5. `inflow_continuity_subcylinder_green` (`pro33`, `generalformula`, `remark35`, lines 974–1093)
     — distributional time slices $m(t) \in (C^1(\overline{\Omega}))'$ on $[0, T]$, subcylinder
     identity on $[t_1, t_2] \times \Omega$ for $\xi \in C^1(\overline{Q}_T)$, and terminal-pairing
     rewrite `eq:seconda` of $\mathcal{M}(m, w)$.

### Group 5 — Gomes–Ricciardi Fenchel–Rockafellar primal–dual theorem (`MFG/Potential`, 4 results)

- **Papers served:** `GomesRicciardi2026` Section 4 (`duality`, `dualityA`, `dualityB`, lines
  1098–1288) and Section 6 (`cor:dual`, lines 1799–1835). Assembles `FenchelRockafellar`,
  `SignedRiesz`, `GR_VARIATIONAL_PLAN` G1–G9, and Group 4.
- **Results:**
  1. `gr_primal_dual_weak_duality` — $-\mathcal{M}(m, w) \le \mathcal{I}(v)$ for all $v \in \mathscr{I}$
     and admissible $(m, w) \in \mathscr{M}$.
  2. `gr_fenchel_rockafellar_existence` (`dualityA`) — under $\inf_{\mathscr{I}} \mathcal{I} > -\infty$
     (equivalently $\exists (m, w) \in \mathscr{M}$ with $\mathcal{M}(m, w) < \infty$), attainment
     of $\min_{\mathscr{M}} \mathcal{M}$ and $-\min_{\mathscr{M}} \mathcal{M} = \inf_{\mathscr{I}} \mathcal{I}$.
  3. `gr_dual_minimizer_unique` (`dualityB`) — a.e. uniqueness of the finite-action minimizer
     $(m, w) \in \mathscr{M}$ from Group 4.1 + `action_strict_integral`.
  4. `gr_dual_energy_inequality` (`cor:dual` / `dual_leq`) — sharp primal–dual optimality
     characterization for relaxed BV minimizers and the unique dual minimizer.

### Group 6 — Viscous and adjoint Fokker–Planck equations on $\mathbb{T}^d$ (`PDEBase/FokkerPlanck`, 4 results)

- **Papers served:** representative MFG target (`plan.md` §14), `Evans2010Adjoint`,
  `GomesPimentelSanchezMorgado2015` & `2016`.
- **Results:**
  1. `stationary_fokkerPlanck_weak_ibp` — $C^2(\mathbb{T}^d) \leftrightarrow H^1(\mathbb{T}^d)$ weak
     form equivalence for $-\nu \Delta m - \operatorname{div}(b\,m) = 0$ (`plan.md` §14 line 1080).
  2. `parabolic_fokkerPlanck_adjoint_pairing` — duality identity pairing sub-/supersolutions of
     $\partial_t u + \nu \Delta u + b \cdot \nabla u$ against weak solutions $\rho \ge 0$ of the
     adjoint Fokker–Planck equation (`Evans2010Adjoint`; GPS 2015 `ADJ1` line 1962).
  3. `adjoint_fokkerPlanck_unit_mass` — nonnegativity and mass conservation $\int_{\mathbb{T}^d} \rho(t) = 1$
     for smooth mass-$1$ terminal approximations.
  4. `fokkerPlanck_entropy_dissipation` — power/entropy dissipation identity (`ent-prod`/`em`, GPS
     2015 lines 1033–1056; `emsupere`, GPS 2016 line 612).

### Group 7 — Dynamic metric Benamou–Brenier formula (`PDEBase/FokkerPlanck`, 4 results; after `v4.36.0` upgrade)

- **Timing:** schedule **after** the `v4.36.0` Mathlib + TauCeti pin upgrade so items 1–2 wrap
  `TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.BenamouBrenier` directly rather than
  duplicating 2,000+ lines of superposition and mollification proofs.
- **Results:**
  1. `benamou_brenier_lower_bound_euclidean` — $W_p(\mu_0, \mu_1)^p \le \int_0^1 \int_{\mathbb{R}^d}
     \|v_t\|_2^p\,d\mu_t\,dt$ for $1 < p < \infty$ (wraps `TauCeti.IsContinuityEquation.wassersteinEDist_rpow_le`).
  2. `benamou_brenier_euclidean_and_convex_compact` — equality and attainment on $\mathbb{R}^d$ and
     on compact convex $K \subset \mathbb{R}^d$ (wraps `TauCeti.isLeast_lintegral_isContinuityEquation`
     and `TauCeti.wassersteinEDist_rpow_eq_sInf_lintegral_isContinuityEquation`).
  3. `benamou_brenier_lower_bound_torus` — periodic lower bound
     `torusWassersteinDist p μ₀ μ₁ ^ p ≤ T^(p-1) ∫_0^T ∫_{𝕋^d} ‖v_t‖_2^p dμ_t dt`.
  4. `benamou_brenier_torus` — periodic Benamou–Brenier attainment and equality on $\mathbb{T}^d$
     using minimal-lattice-shift geodesic interpolation from Group 2.1.

- **Explicitly deferred:** Lions and flat derivatives on $\mathcal{P}_2(\mathbb{T}^d)$ (`book.md`
  line 39). No registered paper or master-equation chapter currently uses Wasserstein differential
  calculus; defer until a paper needing it enters `paper_registry/`.

---

## 5. Imprecisions in the sources (for owner review)

1. **`GomesRicciardi2026` (`final_version.tex`) — data regularity across Sections 2–4 (`lines 379,
   607, 745, 929–934, 1142–1211`):**
   - Problem 1.1 states smooth data on $\overline{Q}_T$, whereas Assumption `hp` (`item1`, line 607)
     only assumes $m_0 \in C(\Omega)$ and $j \in C((0, T) \times \partial\Omega)$ without
     boundedness or integrability on the open sets ($L^\infty$ bounds on $m_0$ and $j$ appear only
     later in `hp3`, line 745, which Section 4 does not invoke).
   - In `prop_regM` (line 930), the estimate writes $\int_\Omega u_T m_0\,dx \ge -\|u_T\|_\infty$,
     implicitly treating $\int_\Omega m_0\,dx \le 1$ even though line 379 explicitly states that
     $m_0 \ge 0$ is *"not necessarily normalized"*; the Lean statement must retain the explicit
     factor $\|m_0\|_{L^1(\Omega)}$.
   - In `dualityA` (lines 1147–1211), Banach-space completeness of $E_1$ and Riesz representation on
     $E_0^*$ require $C^1(\overline{Q}_T)$ and $C(\overline{Q}_T)$ on the compact closure
     $\overline{Q}_T$, not $C^1(Q_T)$ on the open cylinder.
2. **`GomesRicciardi2026` — finiteness hypothesis in `duality` (`lines 1108–1120, 1183–1186`):**
   - Evaluating $\mathcal{I}$ at $v = u_T$ proves $\inf_{\mathscr{I}} \mathcal{I} < +\infty$, not
     $\inf_{\mathscr{I}} \mathcal{I} > -\infty$. Ekeland–Temam Theorem III.4.1 yields dual
     attainment only when $\inf_{\mathscr{I}} \mathcal{I} > -\infty$ (equivalently when at least one
     inflow continuity pair $(m, w) \in \mathscr{M}$ has finite action $\mathcal{M}(m, w) < \infty$,
     e.g. from solving an auxiliary Neumann/inflow problem for compatible $m_0, j$). The theorem
     statement must include $\inf_{\mathscr{I}} \mathcal{I} > -\infty$ (or existence of a feasible
     finite-action pair) explicitly, or construct a feasible pair under explicit regularity on
     $\Omega, m_0, j$.
3. **`GomesRicciardi2026` — order of singular-part exclusion vs $W^{1,\infty}$ testing in
   `dualityA` (`lines 490, 1219–1262`):**
   - Lines 1219–1254 compute $\mathcal{F}^*(\mathbf{D}^*(m, w))$ for general Radon measures $(m, w)$
     on $\overline{Q}_T$ and equate its finiteness domain directly with the weak continuity equation
     `either` (line 490), which tests against $\xi \in W^{1,\infty}(Q_T)$. A discontinuous gradient
     $\nabla \xi \in L^\infty(Q_T)$ cannot be paired unambiguously with singular Radon measures; in
     formalization, `GR_VARIATIONAL_PLAN` G8 (`finite_integral_conjugate_iff`, lines 1255–1262) must
     be applied **first** to force $(m, w) \in L^1(Q_T)$, after which Group 4.3 upgrades $C^1(\overline{Q}_T)$
     tests to $W^{1,\infty}(Q_T)$.
4. **`GomesRicciardi2026` — time-slice regularity in `pro33` vs Corollary `generalformula` and
   `cor:dual` (`lines 977, 1002–1005, 1799`):**
   - Proposition 3.3 (`pro33`, line 977) constructs $m(t) \in (C^1(\overline{\Omega}))'$, yet line
     1004 immediately writes $\int_\Omega \xi(t, x)\,m(t, dx)$ for $\xi \in W^{1,\infty}(Q_T)$,
     whose slice $\xi(t, \cdot)$ is only Lipschitz, not $C^1(\overline{\Omega})$. Likewise,
     Corollary 6.4 (`cor:dual`, line 1799) invokes $m(T)$ assuming only
     $m |D_p H|^2 \in L^1(Q_T)$ without stating $\int_{Q_T} F(t, x, m) < \infty$, which is needed
     to place $(m, w)$ in $L^\theta(Q_T)$ for $\theta > 1$ in `pro33`.
5. **`GomesRicciardi2026` — strict convexity remark vs uniqueness proof (`rem21` line 631,
   `vanish_Fstar` line 653, `dualityB` lines 1270–1288):**
   - Remark 2.1 states $F^*$ is strictly convex from strict convexity of $F$, whereas Lemma 2.2
     (`vanish_Fstar`, line 653) shows $F^*(t, x, s) = 0$ identically for $s \le f(t, x, 0)$. In
     addition, the perspective $m L(x, w/m)$ is $1$-homogeneous along rays $(m, w) \mapsto \lambda(m, w)$
     rather than jointly strictly convex by itself; `dualityB` holds because strict convexity of
     $F(t, x, \cdot)$ on $[0, \infty)$ forces $m^0 = m^1$ a.e. first, and strict convexity of
     $L(x, \cdot)$ on $\{m^0 > 0\}$ (plus $w = 0$ a.e. on $\{m = 0\}$ from finite action) then
     forces $w^0 = w^1$ a.e.
6. **`FerreiraGomesUcer2025` (`def:weak`, line 286):**
   - As noted in `FerreiraGomesUcer2025.md` §4.3, the variational inequality $0 \le \int_{\mathbb{T}^d} \dots$
     must bundle integrability of the test integrand explicitly in Lean so non-integrable pairs do
     not satisfy `0 ≤ 0` vacuously.
7. **`GomesUcer2026` (`def.weak.sol`, line 331; `GomesUcer2026-graph.md` `gap:stable-continuous-test`,
   line 3095):**
   - Weak solutions test against continuous $\mu \in C(\overline{Q}; \mathbb{R}_0^+)$ associated
     with smooth Hamilton–Jacobi test trajectories, requiring explicit integration-by-parts /
     approximation care when paired against BV value functions.
8. **`GomesPimentelSanchezMorgado2015` (`ADJ1`, line 1962) & `2016` (`ADJ2`, line 1046):**
   - The adjoint Fokker–Planck equation is written with terminal Dirac delta $\rho(\cdot, \tau) = \delta_{x_0}$
     without a measure-valued parabolic theory; as noted in
     `GomesPimentelSanchezMorgado2015-2016.md` §2.3, formalization should state the adjoint pairing
     for smooth nonnegative unit-mass terminal data approximating $\delta_{x_0}$.
