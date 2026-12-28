# Stochastic Analysis, Heat Semigroup, and Fokker–Planck Link Plan

Scope: plan the stochastic results used across second-order mean-field game theory and the Lean4MFG monograph (`book/structure.toml` and `book.md`): $d$-dimensional Brownian motion, the probabilistic representation of the Euclidean and periodic heat semigroups, Itô's stochastic integral and Itô's formula, stochastic differential equations (SDEs) with Lipschitz coefficients, the forward Fokker–Planck equation as the law of an SDE solution, stochastic Hamilton–Jacobi–Bellman (HJB) verification, and symmetric $N$-player coupling.

---

## 0. The owner's rulings of 17 December 2026

The owner accepted these five recommendations, after Claude read the definitions and statements of the branch `ricardo/oksendal-sde`, which formalizes Øksendal's *Stochastic Differential Equations* (`MR2001996`), at `dd9e029dd`. Where they differ from the rest of this plan, they win. They are rulings on the design and not audits: each note still needs its panel (section 7 of `plan.md`).

| # | Ruling | Lean on the branch |
|---|---|---|
| ST1 | **An $n$-dimensional Brownian motion started at $x$ is defined by its coordinates:** those of $B - x$ are independent real pre-Brownian motions, with almost surely continuous paths for a Brownian motion. The joint laws (2.2.2) are a theorem | `IsPreBrownianMotion`, `IsBrownianMotion` |
| ST2 | **The Itô integral is defined on each interval $[S, T]$, as an element of $L^2(P)$,** by extending the integral of elementary processes to their closure. That the closure is $V(S, T)$, and that the integral has a continuous version, are theorems. This replaces the process-valued definition proposed below for Group S4 | `itoIntegralCLM`, `itoIntegral` |
| ST3 | **The drift $u$ of an Itô process is jointly measurable,** and adapted. The book asks only that it be adapted | `IsItoProcess` |
| ST4 | **Itô's formula takes the joint measurability, adaptedness and almost surely continuous paths of $X$ as hypotheses,** and `IsItoProcess` stays as it is. Before Chapter 5 they get a named structure that extends `IsItoProcess` | Theorem 4.1.2, not yet stated |
| ST5 | **The existence of Brownian motion (Group S3 below) is proved before the chapter goes into the book of results,** since the theorems on the integral assume a Brownian motion, and neither Mathlib nor TauCeti constructs one at the pin | none yet |

### The owner's rulings of 20 December 2026

The owner accepted these rulings on Codex's objections to six notes of Chapters 6–8 (`reviews/<Note>.codex.comparison.md`, 19 December 2026). ST6 keeps a definition as it is; the others change a definition or a note, and are recorded in `docs/SPEC_CHANGES.md`.

| # | Ruling | Lean |
|---|---|---|
| ST6 | **An Itô diffusion asks its Brownian motion $B$ to be jointly measurable** (the field `measurable_brownian`), though Øksendal's Definition 7.1.1 does not. This is a restricted notion, and it restricts nothing essential: on the book's complete probability space an almost surely continuous version of $B$ can be chosen continuous for every $\omega$, by changing it on a null set, and so jointly measurable, with the same Itô integrals, and a Brownian motion for the same filtration when that contains the null sets. The note `Ito-Diffusion` says so | `IsItoDiffusion`, unchanged |
| ST7 | **The noises $U$ and $V$ of the linear filtering problems have almost surely continuous paths,** as ST1 asks of a Brownian motion | `IsLinearFilteringProblem`, `IsLinearFilteringProblemMultidim` |
| ST8 | **The characteristic operator is defined only where $E[\tau_U] > 0$ for every open $U \ni x$,** so that its quotient is never Lean's $0/0$. Every Itô diffusion satisfies it | `HasCharacteristicOperatorAt` |
| ST9 | **The resolvent and the innovation process are total functions whose notes give the domain where they mean what the book says:** jointly measurable processes for the resolvent; square-integrable observations and locally integrable paths for the innovation process, with the Bochner integral's value $0$ outside it | `diffusionResolvent`, `linearClosedSpan`, `innovation`, unchanged |
| ST10 | **Where the characteristic operator has a finite-mean branch, $\tau_U < \infty$ almost surely for all small $U \ni x$,** so the value Lean gives a time at $\infty$ never matters. The $X$-harmonic extension assumes almost surely finite exit from $D$ from every start in $D$, as Example 7.5.6 does (accepted 20 December 2026, on Codex's objections of that day) | `HasCharacteristicOperatorAt`, the `HarmonicExtension` targets |

---

## 1. What the Registered Papers Actually Need

### 1.1 Main Finding: Zero Critical-Path Stochastic Dependencies in Registered Papers

A full line-by-line audit of `paper_registry/ROADMAP.md`, `paper_registry/analysis/`, every `.toml` entry in `paper_registry/`, and all `.tex` sources under `literature/papers/` establishes a sharp distinction between **monograph coverage** (`book.md`) and **paper-level critical paths**:

> **None of the six registered MFG research papers requires Brownian motion, Itô's formula, or an SDE solver in any proof.** Four papers are purely deterministic PDE, variational, or monotone-operator arguments with zero stochastic content in their proofs; the remaining two—the subquadratic and superquadratic Gomes–Pimentel–Sánchez-Morgado papers (`GomesPimentelSanchezMorgado2015`, `GomesPimentelSanchezMorgado2016`)—display stochastic optimal control formulas as motivation, then prove every numbered estimate by deterministic PDE integration by parts against the forward Fokker–Planck / adjoint equation or by periodic heat-kernel convolution.

### 1.2 Paper-by-Paper Audit with Exact Line Citations

| Registered Entry (`paper_registry/`) | Source File & Citekey | Exact Lines Inspected | Stochastic Content & Proof Method Actually Used |
|---|---|---|---|
| **Gomes–Pimentel–Sánchez-Morgado (2015)** (`GomesPimentelSanchezMorgado2015.toml`, Track A/B Paper 4 variant) | `literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex` (`gomesTimeDependentMeanFieldGames2015`, SHA-256 `1d3a05fe...`) | Lines 609–677 (`\section{Lax-Hopf estimate}`, eq. `soc`, Prop. `plb`, eq. `lhe2`); lines 2336–2418 (`\section{Further regularity by the Hopf-Cole transformation}`, eq. `eq:logm`, eq. `lhw`, Cor. `imphk`, eq. `ADJw`, eq. `7z`) | **Motivation only; proofs are deterministic PDE.** Lines 620–632 display the stochastic optimal control value function $u^\epsilon(x, t) = \inf_{\mathbf{v}} \mathbb{E}\int_t^T (L(\mathbf{x}(s), \mathbf{v}(s)) + g_\epsilon(m^\epsilon)(\mathbf{x}(s), s))\,ds + u^\epsilon(\mathbf{x}(T), T)$ (`soc`, citing `[FS]` = `Fleming2006` / `FleSon92`) along $d\mathbf{x} = \mathbf{v}\,ds + \sqrt{2}\,dW_s$, $\mathbf{x}(t) = x$. Proposition 4.1 (`plb`, lines 634–669) is then proved **purely by PDE duality**: multiplying HJB by $\zeta$ solving $\zeta_s + \operatorname{div}(b\zeta) = \Delta \zeta$ (`diflaw2`) and subtracting $\zeta$'s equation multiplied by $u^\epsilon$. Likewise, lines 2345–2360 display a control formula for $w = \ln m$ along $d\mathbf{x} = \mathbf{v}\,ds + \sqrt{2}\,dW_{t-s}$, $\mathbf{x}(t) = x$, followed by the lower bound `lhw` (lines 2362–2373, used only at $b = 0$ in Corollary `imphk`, lines 2375–2397) and the exact adjoint identity `7z` (lines 2402–2418, proved by PDE integration by parts). As noted in `paper_registry/analysis/GomesPimentelSanchezMorgado2015-2016.md` lines 59 and 174 ("5. **Stochastic control.** Unused."), `lhw` is an immediate 4-line consequence of deterministic parabolic duality / Duhamel (Section 5.2 below). |
| **Gomes–Pimentel–Sánchez-Morgado (2016)** (`GomesPimentelSanchezMorgado2016.toml`, Track A/B Paper 4) | `literature/papers/GomesPimentelSanchezMorgado2016/super-April2015.tex` (`gomesTimedependentMeanfieldGames2016a`, SHA-256 `0e38ea1a...`) | Line 257; lines 535–555 (`Proposition [Stochastic Lax-Hopf estimate]`, `plb`, `lhe2`); commented-out `%` lines 980–1010 | **Zero stochastic proofs.** Line 257 mentions "its stochastic optimal control origin" in prose; Proposition 3.1 (`plb`, lines 535–555) carries the title `[Stochastic Lax-Hopf estimate]` while importing the deterministic Fokker–Planck duality proof from GPS 2015 (`[GPM2]`). Lines 980–1010 contain a **commented-out** (`%`) draft proof using $\mathbf{x}(t) = x + \sqrt{2}(W_t - W_\tau)$ (lines 992–995) that the authors replaced in the active text (`imphc0`, lines 936–979) by deterministic periodic heat-kernel convolution. |
| **Ferreira–Gomes–Üçer (2025)** (`FerreiraGomesUcer2025.toml`, Track A Paper 1) | `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex` (`ferreiraSolvingMeanFieldGames2025`) | Lines 228, 255–257 (introductory interpretation of $-\nu \Delta u$ and $\hat{L}$) | **Zero stochastic dependencies.** Stationary monotone-operator formulation in $W^{1,\gamma}(\mathbb{T}^d) \times L^{\gamma'}(\mathbb{T}^d)$. |
| **Gomes–Üçer (2026)** (`GomesUcer2026.toml`, Track A Paper 2) | `literature/papers/GomesUcer2026/main.tex` & non-paper `appendices.tex` (`gomesExistenceStructureFirstOrder2026`) | `main.tex`: 0 hits for Brownian/Itô/martingale/SDE (deterministic control remark at lines 1811–1823); `appendices.tex` lines 337–355 | **Zero stochastic dependencies.** First-order monotone VI and $BV$ compactness on $(0, T) \times \mathbb{T}^d$; even the old `appendices.tex` (lines 337–355) uses deterministic DiPerna–Lions continuity-equation mollification. |
| **Gomes–Ricciardi (2026)** (`GomesRicciardi2026.toml`, Track A Paper 3) | `literature/papers/GomesRicciardi2026/final_version.tex` (`gomesTimeDependentFirstOrder2024`) | Lines 456–460, 1214–1251, 1676–1727, 1799–1837 | **Zero stochastic dependencies.** First-order Neumann MFG via Fenchel–Rockafellar convex duality and deterministic tent-curve action bounds (`CONTROL-PLAN` Groups C1–C2). |
| **Ferreira–Gomes–Tada (2021)** (`FerreiraGomesTada2021.toml`, candidate) | `literature/papers/FerreiraGomesTada2021/FGT_Jan2020.tex` (`FeGoTa21`) | Lines 291–312 (deterministic Lagrangian motivation); lines 3513, 3564 (bibliography only) | **Zero stochastic dependencies.** Degenerate second-order parabolic MFG weak solutions via Minty monotonicity in high-order Hilbert Sobolev spaces $H^{2k}$. |
| **Evans (2010 Adjoint)** (`Evans2010Adjoint.toml`, supporting PDE paper) | `literature/papers/Evans2010Adjoint/Evans2010Adjoint.pdf` (`E3`) | Sections 1–2 | **Zero stochastic dependencies.** Introduces deterministic linear adjoint PDE testing specifically to avoid stochastic/viscosity representation formulas. |

### 1.3 Architectural Consequence: Two-Tier Stochastic Roadmap

Because no registered paper is blocked on Itô calculus, the stochastic program should **never block** Track A or Track B paper formalization (`PARABOLIC-PLAN` and `CONTROL-PLAN` Group C5 already supply deterministic heat-kernel and Fokker–Planck duality proofs for GPS 2015/2016). Instead, stochastic formalization serves two clean purposes in `book/structure.toml` and `book.md`:

1. **Tier 1 — Immediate Zero-Itô Bridge (Groups S1–S3):**
   - Mathlib `v4.35.0` **already** contains 1D Brownian motion (`ProbabilityTheory.IsPreBrownianReal`, `ProbabilityTheory.IsBrownianReal`), multivariate Gaussians (`ProbabilityTheory.stdGaussian`, `ProbabilityTheory.multivariateGaussian`), filtrations, martingales, and countable Ionescu–Tulcea (`ProbabilityTheory.Kernel.traj`).
   - With **zero stochastic-integral prerequisites**, Groups S1–S2 lift Mathlib's `IsBrownianReal` to $d$-dimensional Euclidean space (`AnalysisBase/Stochastic`), prove the **probabilistic representation of the Euclidean and periodic heat semigroups** (`PDEBase/Parabolic`), establish **Dynkin's generator identity along deterministic-drift Brownian motion**, and formalize the exact Brownian constant/deterministic-drift Lax–Hopf bound sketched in GPS 2016 (`super-April2015.tex:992–995`). Group S3 constructs a concrete `IsBrownianReal` witness via the Lévy–Ciesielski Schauder series over countable i.i.d. Gaussians, bypassing uncountable Kolmogorov extension.
2. **Tier 2 — Full Stochastic Calculus, SDEs, Fokker–Planck Law, and $N$-Player Limit (Groups S4–S7):**
   - Delivers the monograph chapters promised in `book.md`:
     - `AnalysisBase/Stochastic` (`book.md` line 42: *Stochastic preliminaries: Brownian motion, Itô's formula, SDEs with Lipschitz coefficients*) — Groups S4–S6;
     - `PDEBase/FokkerPlanck` (`book.md` line 93: *Fokker–Planck equation as the law of an SDE solution*) and `PDEBase/Control` (`book.md` line 83: *Stochastic optimal control and HJB verification*, `Fleming2006`, `Touzi2013`, `YongZhou`) — Group S7;
     - `MFG/NPlayer` (`book.md` line 128: *N-player differential games, empirical measures, and propagation of chaos*, `ll2`, `huangLargePopulationStochastic2006`, `carmona2018probabilistic`, `Sz`) — Group S7.

---

## 2. What Mathlib, `lean/`, and Read-Only Siblings Already Have

Confirmed by direct search of `.lake/packages/mathlib/Mathlib` (Lean `v4.35.0`, commit `56a005855ea17e0b0958f73ec801ae140b0a1679`; identical 141-file `Mathlib/Probability/` tree on live `main`), this repository's `lean/` and pending task branches, and the cleared read-only sibling repositories.

### 2.1 Pinned Mathlib (`Mathlib/Probability/`, `MeasureTheory/`, `Analysis/SpecialFunctions/Gaussian/`)

Targeted keyword searches across `Mathlib/Probability/` returned **103 matches** for `brownian` (2 files), **430 matches** for `martingale` (7 files), **207 matches** for `stoppingTime` (6 files), and **0 matches** for `ito` (0 files across all of `Mathlib/`).

#### A. Brownian Motion (`Mathlib/Probability/BrownianMotion/`)
- `GaussianProjectiveFamily.lean` (`namespace ProbabilityTheory.BrownianReal`):
  - `covMatrix (I : Finset ℝ≥0) : Matrix I I ℝ` (`min s t`), `posSemidef_covMatrix`, `covMatrix_submatrix`.
  - `projectiveFamily (I : Finset ℝ≥0) : Measure (I → ℝ)` (defined via `multivariateGaussian 0 (covMatrix I)`), `isGaussian_projectiveFamily`, `integral_id_projectiveFamily`, `covariance_eval_projectiveFamily`, `variance_eval_projectiveFamily`.
  - `measurePreserving_eval_projectiveFamily` (marginal at `s` is `gaussianReal 0 s`), `measurePreserving_eval_sub_eval_projectiveFamily` (increment `x s - x t` has law `gaussianReal 0 (nndist s.1 t.1)`), `isProjectiveMeasureFamily_projectiveFamily`, `measurePreserving_restrict_projectiveFamily`.
- `Basic.lean` (`namespace ProbabilityTheory`):
  - `IsPreBrownianReal (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop` (finite-dimensional laws match `BrownianReal.projectiveFamily`).
  - `IsBrownianReal (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop` (`extends IsPreBrownianReal X P` with `cont : ∀ᵐ ω ∂P, Continuous (X · ω)`).
  - `IsPreBrownianReal.congr`, `IsPreBrownianReal.isGaussianProcess`, `IsPreBrownianReal.aemeasurable`, `IsPreBrownianReal.hasLaw_eval`, `IsPreBrownianReal.eval_zero_ae_eq_zero`, `IsPreBrownianReal.hasLaw_sub`, `IsPreBrownianReal.integral_eval`, `IsPreBrownianReal.integrable_eval`, `IsPreBrownianReal.covariance_eval`, `IsPreBrownianReal.hasIndepIncrements`.
  - Characterization theorems: `IsGaussianProcess.isPreBrownianReal_of_covariance`, `HasIndepIncrements.isPreBrownianReal_of_hasLaw`.
  - Invariances & weak Markov property: `IsPreBrownianReal.neg`, `IsPreBrownianReal.smul`, `IsPreBrownianReal.inv`, `IsPreBrownianReal.shift`, `IsPreBrownianReal.indepFun_shift` (`IndepFun (fun ω t ↦ B (t₀ + t) ω - B t₀ ω) (fun ω (t : Set.Iic t₀) ↦ B t ω) P`), and `IsBrownianReal.neg`, `IsBrownianReal.smul`, `IsBrownianReal.shift`, `IsBrownianReal.tendsto_nhds_zero`.

#### B. Gaussian Measures, Processes, and Independent Increments (`Mathlib/Probability/Distributions/Gaussian/`, `Independence/Process/`)
- `Real.lean`: `gaussianPDFReal`, `gaussianPDF`, `gaussianReal (μ : ℝ) (v : ℝ≥0) : Measure ℝ`, `gaussianReal_of_var_ne_zero`, `gaussianReal_zero_var`, `integral_gaussianReal_eq_integral_smul`, `gaussianReal_map_const_mul`, `gaussianReal_add_const`, `complexMGF_gaussianReal`.
- `Basic.lean`, `CharFun.lean`, `Fernique.lean`: `IsGaussian`, `IsGaussian.charFunDual_eq`, `IsGaussian.ext`, `IsGaussian.exists_integrable_exp_sq` (Fernique's theorem in Banach spaces!), `IsGaussian.memLp_id` (`∀ p : ℝ≥0, MemLp id p μ`), `IsGaussian.memLp_two_id`.
- `Multivariate.lean`:
  - `stdGaussian (E : Type*) : Measure E` on any finite-dimensional real inner product space `E`, `integral_id_stdGaussian`, `variance_dual_stdGaussian`, `charFun_stdGaussian`, `covarianceBilin_stdGaussian`, `map_pi_eq_stdGaussian`, `stdGaussian_eq_map_pi_orthonormalBasis`.
  - `multivariateGaussian (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) : Measure (EuclideanSpace ℝ ι)`, `multivariateGaussian_zero_one`, `isGaussian_multivariateGaussian`, `integral_id_multivariateGaussian`, `covarianceBilin_multivariateGaussian`, `covariance_eval_multivariateGaussian`, `charFun_multivariateGaussian`, `measurePreserving_restrict₂_multivariateGaussian`.
- `HasGaussianLaw/{Def,Basic,Independence}.lean` & `IsGaussianProcess/{Def,Basic,Independence}.lean`:
  - `HasLaw`, `HasGaussianLaw`, `IsGaussianProcess`, `IsGaussianProcess.iIndepFun_of_covariance_strongDual`, `IsGaussianProcess.iIndepFun_of_covariance_inner`, `IsGaussianProcess.iIndepFun_of_covariance_eq_zero`, `IsGaussianProcess.indepFun_of_covariance_inner`.
- `Independence/Process/HasIndepIncrements/{Basic,IsGaussianProcess}.lean`: `HasIndepIncrements`, `HasIndepIncrements.indepFun_eval_sub`, `HasIndepIncrements.isGaussianProcess`.
- Analytic Gaussian integrals (`Analysis/SpecialFunctions/Gaussian/`): `integral_gaussian`, `integrable_rpow_mul_exp_neg_mul_sq`, `fourierIntegral_gaussian`, `Complex.tsum_exp_neg_quadratic`, `Real.tsum_exp_neg_mul_int_sq`.

#### C. Filtrations, Stopping Times, Kolmogorov Condition, and Projective / Ionescu–Tulcea Constructions
- `Process/Filtration.lean`: `MeasureTheory.Filtration`, `SigmaFiniteFiltration`, `Filtration.condExp_condExp`, `Filtration.rightCont` (`𝓕₊`), `Filtration.IsRightContinuous`, `Filtration.natural`, `Filtration.natural_eq_comap`, `Filtration.piLE`, `Filtration.piFinset`.
- `Process/Adapted.lean` & `Predictable.lean`: `Adapted`, `StronglyAdapted`, `StronglyAdapted.isStronglyProgressive_of_continuous` (crucial for continuous integrands in Itô integrals!), `IsProgressive`, `IsStronglyProgressive`, `Filtration.predictable`, `IsStronglyPredictable`.
- `Process/Stopping.lean` & `HittingTime.lean`: `IsStoppingTime`, `IsStoppingTime.measurableSpace`, `IsStoppingTime.min`, `IsStoppingTime.max`, `isStoppingTime_of_measurableSet_lt_of_isRightContinuous`, `stoppedProcess`, `stoppedValue`, `hittingBtwn`, `hittingAfter`, `Adapted.isStoppingTime_hittingBtwn`.
- `Process/Indistinguishable.lean` & `LocalProperty.lean` & `PartitionFiltration.lean`: `ProbabilityTheory.Indistinguishable`, `IsPreLocalizingSequence`, `IsLocalizingSequence`, `Locally` (ready-made localization framework for local martingales!), `partitionFiltration`, `countableFiltration`.
- `Process/Kolmogorov.lean`: `ProbabilityTheory.IsKolmogorovProcess`, `IsAEKolmogorovProcess`, `IsKolmogorovProcess.mk_of_secondCountableTopology`.
- `Kernel/IonescuTulcea/{PartialTraj,Traj,Maps}.lean` & `MeasureTheory/Constructions/{Cylinders,Projective,ProjectiveFamilyContent}.lean`: `ProbabilityTheory.Kernel.traj` (countable-horizon Ionescu–Tulcea measure extension on `Π n : ℕ, X n`), `IsProjectiveMeasureFamily`, `IsProjectiveLimit`, `projectiveFamilyContent`.

#### D. Martingales (`Mathlib/Probability/Martingale/`)
- `Basic.lean`: `MeasureTheory.Martingale`, `Supermartingale`, `Submartingale` (polymorphic over arbitrary `[Preorder ι]`, including `ℝ≥0`, and Banach space `E`), `martingale_condExp`, `Submartingale.pos`, `Martingale.add`, `Martingale.sub`, `Martingale.smul`.
- `OptionalStopping.lean` & `OptionalSampling.lean`: `Submartingale.stoppedProcess`, `Submartingale.expected_stoppedValue_mono` (`[LinearOrder ι] [LocallyFiniteOrder ι]`), `maximal_ineq` (`ℕ`-indexed Doob weak-(1,1) maximal inequality), `Martingale.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range`, `Martingale.stoppedValue_ae_eq_condExp_of_le_const`.
- `Convergence.lean`, `Upcrossing.lean`, `Centering.lean`, `BorelCantelli.lean`: `Submartingale.ae_tendsto_limitProcess`, `Submartingale.tendsto_eLpNorm_one_limitProcess`, `Martingale.ae_eq_condExp_limitProcess`, `predictablePart`, `martingalePart` (`ℕ`-indexed Doob decomposition), Lévy's conditional Borel–Cantelli lemma.

#### E. Gaps Confirmed in Mathlib `v4.35.0`
1. **No existence theorem `exists_isBrownianReal` yet:** `GaussianProjectiveFamily.lean:25–26` explicitly notes that Kolmogorov's extension theorem to uncountable products `ℝ≥0 → ℝ` is not yet in Mathlib, and `Kolmogorov.lean` defines `IsKolmogorovProcess` without proving the Kolmogorov–Chentsov continuous-modification theorem (`BrownianMotion/Basic.lean:72–74` reserves `IsPreBrownianReal.mk` for later). *Bypass:* countable Ionescu–Tulcea (`ProbabilityTheory.Kernel.traj` / `Measure.infinitePi` of `gaussianReal 0 1`) **is** in Mathlib, so Lévy–Ciesielski's Schauder-function series constructs `IsBrownianReal` directly without uncountable Kolmogorov extension or Kolmogorov–Chentsov (Group S3).
2. **No continuous-time Doob $L^p$ ($p > 1$) maximal inequality or continuous-time optional stopping:** `OptionalStopping.lean` proves `maximal_ineq` on `ℕ` and `expected_stoppedValue_mono` under `[LocallyFiniteOrder ι]`. Continuous-time $L^2$ Doob maximal inequality for continuous martingales follows in ~80 lines by dyadic discretization (`OptionalStopping.maximal_ineq` + Marcinkiewicz/$L^p$ layer check + sample-path continuity; Group S4).
3. **Zero Itô calculus or SDE declarations (`ito`: 0 hits):** No quadratic variation, no elementary or $L^2$-progressive stochastic integral, no Itô isometry, no Burkholder–Davis–Gundy inequality, no Itô's formula, and no Lipschitz SDE solver.

### 2.2 This Project's `lean/`, Pending Branches, and Read-Only Siblings

- **This repository (`lean/` in `STOCHASTIC-PLAN` and on `main`):**
  - **0 stochastic declarations.**
  - Reusable analytical infrastructure already proved:
    - `AnalysisBase/Domains/{TorusModel,TorusWeakDerivative,PeriodicConvolution,TorusSmoothing}.lean`: `IsPeriodic`, `torusMeasure`, `SmoothPeriodic`, `young_periodic`.
    - `AnalysisBase/Lp/{Holder,Lyapunov,MinkowskiIntegral,Duality,Reflexive}.lean`: `eLpNorm_lyapunov`, `lintegral_Lp_lintegral_le` (Minkowski's integral inequality).
    - `AnalysisBase/TimeSpaces/CauchyLipschitz.lean` (on `work/ODE-PICARD`): `gronwall_integral_le` (integral Grönwall inequality—directly reusable for SDE $L^2$ moment and pathwise stability in Group S6!) and deterministic Banach-space Picard–Lindelöf (`exists_unique_picard_global`).
  - Adjacent plans:
    - `PARABOLIC-PLAN` (`docs/PARABOLIC_PLAN.md`): owns deterministic `periodicHeatKernel`, $L^q$/gradient-$L^q$ decay, Duhamel, parabolic comparison, and smooth-drift Fokker–Planck PDE solvability.
    - `CONTROL-PLAN` (`docs/CONTROL_PLAN.md`): owns deterministic `conjugate`-based MFG Lagrangian `L(x, v)`, Hopf–Lax, deterministic DPP/verification, and Group C5's deterministic Fokker–Planck PDE duality proof of `plb` / `lhe2`.
- **Cleared read-only siblings (`LpSpaces`, `WeakStrongUniqueness`, `stationary MFG`, `LeanForMFG`, `DeGiorgi`, `Seminars`, `priceMajidMelihKhaled`):**
  - Searched all 586 `.lean` files across all seven folders for `brownian`, `martingale`, `stopping`, `ito`, `sde`, `fokker`, `heatKernel`: **0 stochastic declarations**. (`NavierStokesAndEuler` is not an approved source in `plan.md` §14 and is not used.)

---

## 3. Proposed Exact Lean 4 Statements for the First Useful Groups

### 3.1 Setting Choices (`plan.md` §14), Non-Vacuity, and New-Definitions Policy

1. **Spatial and temporal types (`plan.md` §14):**
   - Multidimensional Brownian motion, heat semigroups, Itô processes, and SDEs live on `EuclideanSpace ℝ (Fin d)` so that `‖·‖`, inner products, `fderiv ℝ`, `multivariateGaussian`, and `AnalysisBase.Domains.IsPeriodic` match `PDEBase` and `MFG` without coordinate-type coercions.
   - Brownian time is indexed by `ℝ≥0` to compose directly with Mathlib's `ProbabilityTheory.IsBrownianReal (X : ℝ≥0 → Ω → ℝ) P`, bridged to `t : ℝ` ($t \ge 0$) via `t.toNNReal`.
   - Probability space `(Ω, mΩ, P)` is polymorphic in Groups S1–S2 and S4–S7: theorems take `{B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}` with coordinatewise `IsBrownianReal` and `iIndepFun` as explicit hypotheses rather than locking callers to a canonical Wiener space.
2. **Important `import Mathlib` scoping rule for `ω`:**
   - Under `import Mathlib`, writing `open scoped ContDiff` activates the notation `ω` for analytic regularity `(⊤ : ContDiff.ℕ∞ω)`, which shadows sample-point binders `fun ω => ...` and `∀ᵐ ω ∂P, ...`. Stochastic modules must therefore **omit `ContDiff` from `open scoped`** (writing `ContDiff ℝ 2` directly, or `(⊤ : ContDiff.ℕ∞ω)` when $C^\omega$ is ever needed).
3. **Non-vacuity (`AGENTS.md`):**
   - Every `∫ ω, ... ∂P` and `∫ s in t..T, ...` is paired with an explicit `Integrable` / `IntervalIntegrable` conclusion or boundedness + continuity hypotheses that guarantee integrability against Gaussian laws (`IsGaussian.memLp_id`).
   - Time derivatives `deriv (fun r => u r y) s` are evaluated strictly on `s ∈ Ioo t T` where `DifferentiableAt ℝ` holds, paired with `ContinuousOn` on `Icc t T ×ˢ univ`.
4. **New `Spec/` definitions policy (owner approval required for any definition):**
   - **Group S1 (First Useful Group, `AnalysisBase/Stochastic`) and Group S2 (`PDEBase/Parabolic`) require ZERO new definitions.** Mathlib's `(∀ i : Fin d, IsBrownianReal (fun t ω => B t ω i) P)` and `iIndepFun (fun (i : Fin d) ω (t : ℝ≥0) => B t ω i) P` already express $d$-dimensional Brownian motion concisely (and work on uncountable `ℝ≥0` via `iIndepFun.iIndepFun_process₀`).
   - *Optional convenience predicate (owner decision, not required):* If a single bundled hypothesis is desired later for book exposition, a 2-field `Prop` structure `AnalysisBase.Stochastic.IsEuclideanBrownian` in `lean/AnalysisBase/Spec/Stochastic/Brownian.lean` can bundle `coord : ∀ i, IsBrownianReal ...` and `indep : iIndepFun ...`.
   - **Later Tier-2 groups require ONLY ONE unavoidable new `Spec/` definition (requiring owner approval before Group S4 challenges are frozen):**
     - **`AnalysisBase.Stochastic.itoIntegral`** (proposed in `lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean` for Group S4): maps a filtration `𝓕`, a $d$-dimensional `𝓕`-Brownian motion `B`, a progressively measurable $L^2(\Omega \times [0, T])$ matrix-valued integrand `G : ℝ → Ω → Matrix (Fin n) (Fin d) ℝ` (or continuous linear map `EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)`), and `T : ℝ≥0` to its continuous $L^2$-martingale stochastic integral process `ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)` (choosing a continuous modification so pathwise SDEs and Itô's formula are stated cleanly). Once `itoIntegral` is in `Spec/`, Itô processes (Group S5), strong SDE solutions (Group S6), and Fokker–Planck SDE laws (Group S7) can all be written directly as integral equations without further mandatory `Spec/` definitions.

### 3.2 Scratch-Compiled Statements: Group S1 (`AnalysisBase/Stochastic`) and Group S2 (`PDEBase/Parabolic`)

All **nine** theorem statements below (5 in Group S1, the first useful group in `AnalysisBase/Stochastic`, plus 4 in Group S2, the immediate heat-semigroup and deterministic-drift Lax–Hopf group in `PDEBase/Parabolic`) were compiled together in `~/.gemini/antigravity/brain/0ae2f498-b6e6-4cff-95ae-7ec0c03cf204/scratch/StochasticPlanScratch.lean` via `lake env lean` against pinned Mathlib (`56a005855ea1`) with **zero errors** and only the 9 expected `declaration uses 'sorry'` warnings:

```lean
import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal NNReal BigOperators

noncomputable section

namespace AnalysisBase.Stochastic

/-- **Path continuity and zero initial value for `d`-dimensional Brownian motion.**
If each coordinate of `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)` is a real Brownian motion
under `P`, then `P` is a probability measure and almost every sample path `t ↦ B t ω` is
continuous on `ℝ≥0` and vanishes at `t = 0`. -/
theorem euclidean_brownian_continuous_and_zero {d : ℕ} (hd : 0 < d)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : ∀ i : Fin d, IsBrownianReal (fun t ω => B t ω i) P) :
    IsProbabilityMeasure P ∧
      ∀ᵐ ω ∂P, Continuous (fun t => B t ω) ∧ B 0 ω = 0 := by
  sorry

/-- **Multivariate Gaussian increment law of `d`-dimensional Brownian motion.**
If `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)` has mutually independent real Brownian
coordinates under `P`, then for all `s t : ℝ≥0`, the increment `B t - B s` has the centered
isotropic multivariate Gaussian law with covariance `|t - s| I_d`. -/
theorem euclidean_brownian_hasLaw_sub {d : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : ∀ i : Fin d, IsBrownianReal (fun t ω => B t ω i) P)
    (hindep : iIndepFun (fun (i : Fin d) ω (t : ℝ≥0) => B t ω i) P)
    (s t : ℝ≥0) :
    HasLaw (fun ω => B t ω - B s ω)
      (multivariateGaussian 0 ((nndist s.1 t.1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  sorry

/-- **Second-moment identity and `L^p` integrability of Brownian increments in `ℝ^d`.**
For any `s t : ℝ≥0` and `p : ℝ≥0`, the increment `B t - B s` belongs to `L^p(P)` and
satisfies `𝔼[‖B t - B s‖²] = d · |t - s|`. -/
theorem euclidean_brownian_moments_sub {d : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : ∀ i : Fin d, IsBrownianReal (fun t ω => B t ω i) P)
    (hindep : iIndepFun (fun (i : Fin d) ω (t : ℝ≥0) => B t ω i) P)
    (s t : ℝ≥0) :
    (∀ p : ℝ≥0, MemLp (fun ω => B t ω - B s ω) p P) ∧
      Integrable (fun ω => ‖B t ω - B s ω‖ ^ 2) P ∧
      ∫ ω, ‖B t ω - B s ω‖ ^ 2 ∂P = (d : ℝ) * (nndist s.1 t.1 : ℝ) := by
  sorry

/-- **Weak Markov shift property for `d`-dimensional Brownian motion.**
For any `t₀ : ℝ≥0`, the shifted increment process `t ↦ B (t₀ + t) - B t₀` has mutually
independent real Brownian coordinates and is independent of the past `(B t)_{t ≤ t₀}`. -/
theorem euclidean_brownian_shift {d : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : ∀ i : Fin d, IsBrownianReal (fun t ω => B t ω i) P)
    (hindep : iIndepFun (fun (i : Fin d) ω (t : ℝ≥0) => B t ω i) P)
    (t₀ : ℝ≥0) :
    (∀ i : Fin d, IsBrownianReal (fun t ω => B (t₀ + t) ω i - B t₀ ω i) P) ∧
      iIndepFun (fun (i : Fin d) ω (t : ℝ≥0) => B (t₀ + t) ω i - B t₀ ω i) P ∧
      IndepFun (fun ω (t : ℝ≥0) => B (t₀ + t) ω - B t₀ ω)
        (fun ω (t : Set.Iic t₀) => B t ω) P := by
  sorry

/-- **Martingale and Lévy quadratic-martingale properties of `d`-dimensional Brownian motion.**
If each `B t` is strongly measurable, then with respect to its natural filtration
`Filtration.natural B hBm`, both `B` and `t ↦ ‖B t‖² - d · t` are `P`-martingales. -/
theorem euclidean_brownian_martingale_and_quadratic {d : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hBm : ∀ t : ℝ≥0, StronglyMeasurable (B t))
    (hB : ∀ i : Fin d, IsBrownianReal (fun t ω => B t ω i) P)
    (hindep : iIndepFun (fun (i : Fin d) ω (t : ℝ≥0) => B t ω i) P) :
    Martingale B (Filtration.natural B hBm) P ∧
      Martingale (fun (t : ℝ≥0) ω => ‖B t ω‖ ^ 2 - (d : ℝ) * (t : ℝ))
        (Filtration.natural B hBm) P := by
  sorry

end AnalysisBase.Stochastic

namespace PDEBase.Parabolic

/-- **Gaussian convolution identity for Brownian expectations on `ℝ^d`.**
For `d > 0`, diffusivity `ν > 0`, time `t > 0`, and bounded continuous `f : ℝ^d → ℝ`,
`𝔼[f(x + √(2ν) B_t)]` equals the convolution of `f` with the Euclidean heat kernel
`(4πνt)^(-d/2) exp(-‖y‖² / (4νt))`. -/
theorem brownian_gaussian_convolution_eq {d : ℕ} (hd : 0 < d)
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : ∀ i : Fin d, IsBrownianReal (fun s ω => B s ω i) P)
    (hindep : iIndepFun (fun (i : Fin d) ω (s : ℝ≥0) => B s ω i) P)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfc : Continuous f)
    (hfb : ∃ M : ℝ, ∀ y, |f y| ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω => f (x + Real.sqrt (2 * ν) • B t.toNNReal ω)) P ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
        (4 * Real.pi * ν * t) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖y‖ ^ 2 / (4 * ν * t)) * f (x - y)) volume ∧
      ∫ ω, f (x + Real.sqrt (2 * ν) • B t.toNNReal ω) ∂P =
        ∫ y : EuclideanSpace ℝ (Fin d),
          (4 * Real.pi * ν * t) ^ (-(d : ℝ) / 2) *
            Real.exp (-‖y‖ ^ 2 / (4 * ν * t)) * f (x - y) := by
  sorry

/-- **Probabilistic representation of the heat semigroup on `ℝ^d` (and `𝕋^d` lifts).**
For bounded continuous initial data `u₀ : ℝ^d → ℝ` and diffusivity `ν > 0`, the Brownian
expectation `u t x = 𝔼[u₀(x + √(2ν) B_t)]` satisfies `u 0 = u₀`, is continuous on
`[0, ∞) × ℝ^d` when `u₀` is uniformly continuous, preserves spatial translation-invariance
periods, and solves the classical heat equation `∂_t u = ν Δu` on `(0, ∞) × ℝ^d`. -/
theorem brownian_heat_semigroup_euclidean {d : ℕ} (hd : 0 < d) {ν : ℝ} (hν : 0 < ν)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : ∀ i : Fin d, IsBrownianReal (fun s ω => B s ω i) P)
    (hindep : iIndepFun (fun (i : Fin d) ω (s : ℝ≥0) => B s ω i) P)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀c : UniformContinuous u₀)
    (hu₀b : ∃ M : ℝ, ∀ y, |u₀ y| ≤ M) :
    let u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t x => ∫ ω, u₀ (x + Real.sqrt (2 * ν) • B t.toNNReal ω) ∂P
    (∀ x, u 0 x = u₀ x) ∧
      ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ) ∧
      (∀ a : EuclideanSpace ℝ (Fin d),
        (∀ x, u₀ (x + a) = u₀ x) → ∀ t x, u t (x + a) = u t x) ∧
      ∀ t > 0, ContDiff ℝ 2 (u t) ∧
        (∀ x, DifferentiableAt ℝ (fun s => u s x) t) ∧
        ∀ x, deriv (fun s => u s x) t =
          ν * ∑ i : Fin d,
            fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) := by
  sorry

/-- **Dynkin generator identity for deterministic-drift Brownian motion on `ℝ^d`.**
Along `X s ω = x + ∫_t^s v(r) dr + √(2ν) (B_s ω - B_t ω)`, any classical `C^{1,2}` function
`u` on `[t, T] × ℝ^d` with bounded spatial/temporal derivatives satisfies
`𝔼[u(T, X_T)] - u(t, x) = ∫_t^T 𝔼[(∂_s u + v(s) · ∇u + ν Δu)(s, X_s)] ds`. -/
theorem dynkin_drifted_brownian {d : ℕ} (hd : 0 < d)
    {t T ν : ℝ} (ht0 : 0 ≤ t) (htT : t < T) (hν : 0 < ν)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : ∀ i : Fin d, IsBrownianReal (fun s ω => B s ω i) P)
    (hindep : iIndepFun (fun (i : Fin d) ω (s : ℝ≥0) => B s ω i) P)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hvc : ContinuousOn v (Icc t T))
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (huc : ContinuousOn (Function.uncurry u) (Icc t T ×ˢ univ))
    (hux : ∀ s ∈ Icc t T, ContDiff ℝ 2 (u s))
    (hut : ∀ s ∈ Ioo t T, ∀ y, DifferentiableAt ℝ (fun r => u r y) s)
    (hub : ∃ M : ℝ, (∀ s ∈ Icc t T, ∀ y, |u s y| ≤ M ∧ ‖fderiv ℝ (u s) y‖ ≤ M ∧
        ‖fderiv ℝ (fderiv ℝ (u s)) y‖ ≤ M) ∧
      ∀ s ∈ Ioo t T, ∀ y, |deriv (fun r => u r y) s| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    let X : ℝ → Ω → EuclideanSpace ℝ (Fin d) := fun s ω =>
      x + (∫ r in t..s, v r) + Real.sqrt (2 * ν) • (B s.toNNReal ω - B t.toNNReal ω)
    Integrable (fun ω => u T (X T ω)) P ∧
      IntervalIntegrable (fun s =>
        ∫ ω, (deriv (fun r => u r (X s ω)) s +
          (∑ i : Fin d, v s i * fderiv ℝ (u s) (X s ω) (EuclideanSpace.single i 1)) +
          ν * ∑ i : Fin d,
            fderiv ℝ (fderiv ℝ (u s)) (X s ω) (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1)) ∂P) volume t T ∧
      ∫ ω, u T (X T ω) ∂P - u t x =
        ∫ s in t..T, ∫ ω, (deriv (fun r => u r (X s ω)) s +
          (∑ i : Fin d, v s i * fderiv ℝ (u s) (X s ω) (EuclideanSpace.single i 1)) +
          ν * ∑ i : Fin d,
            fderiv ℝ (fderiv ℝ (u s)) (X s ω) (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1)) ∂P := by
  sorry

/-- **Probabilistic deterministic-drift Lax–Hopf upper bound for viscous HJB subsolutions.**
If `u` is a classical subsolution of `-∂_s u + H(y, ∇u) - ν Δu ≤ f(s, y)` on `(t, T) × ℝ^d`
with bounded derivatives and `-H(y, p) - q · p ≤ L(y, q)`, then along
`X s ω = x + ∫_t^s v(r) dr + √(2ν) (B_s ω - B_t ω)`,
`u(t, x) ≤ 𝔼[u(T, X_T)] + ∫_t^T 𝔼[L(X_s, v(s)) + f(s, X_s)] ds`. -/
theorem brownian_deterministic_drift_lax_hopf {d : ℕ} (hd : 0 < d)
    {t T ν : ℝ} (ht0 : 0 ≤ t) (htT : t < T) (hν : 0 < ν)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : ∀ i : Fin d, IsBrownianReal (fun s ω => B s ω i) P)
    (hindep : iIndepFun (fun (i : Fin d) ω (s : ℝ≥0) => B s ω i) P)
    {H L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hLC : Continuous (Function.uncurry L))
    (hLb : ∀ R : ℝ, ∃ M : ℝ, ∀ y q, ‖q‖ ≤ R → |L y q| ≤ M)
    (hfy : ∀ y p q, -H y p - (∑ i : Fin d, q i * p i) ≤ L y q)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hfc : ContinuousOn (Function.uncurry f) (Icc t T ×ˢ univ))
    (hfb : ∃ M : ℝ, ∀ s ∈ Icc t T, ∀ y, |f s y| ≤ M)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hvc : ContinuousOn v (Icc t T))
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (huc : ContinuousOn (Function.uncurry u) (Icc t T ×ˢ univ))
    (hux : ∀ s ∈ Icc t T, ContDiff ℝ 2 (u s))
    (hut : ∀ s ∈ Ioo t T, ∀ y, DifferentiableAt ℝ (fun r => u r y) s)
    (hub : ∃ M : ℝ, (∀ s ∈ Icc t T, ∀ y, |u s y| ≤ M ∧ ‖fderiv ℝ (u s) y‖ ≤ M ∧
        ‖fderiv ℝ (fderiv ℝ (u s)) y‖ ≤ M) ∧
      ∀ s ∈ Ioo t T, ∀ y, |deriv (fun r => u r y) s| ≤ M)
    (hsub : ∀ s ∈ Ioo t T, ∀ y,
      -deriv (fun r => u r y) s +
        H y (WithLp.toLp 2 fun i : Fin d => fderiv ℝ (u s) y (EuclideanSpace.single i 1)) -
        ν * (∑ i : Fin d,
          fderiv ℝ (fderiv ℝ (u s)) y (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1)) ≤ f s y)
    (x : EuclideanSpace ℝ (Fin d)) :
    let X : ℝ → Ω → EuclideanSpace ℝ (Fin d) := fun s ω =>
      x + (∫ r in t..s, v r) + Real.sqrt (2 * ν) • (B s.toNNReal ω - B t.toNNReal ω)
    u t x ≤ ∫ ω, u T (X T ω) ∂P +
      ∫ s in t..T, ∫ ω, (L (X s ω) (v s) + f s (X s ω)) ∂P := by
  sorry

end PDEBase.Parabolic
```

---

## 4. Deliverable Groups Mapped to `book/structure.toml`

Ordered smallest-useful-first, with 3 to 5 results per group and explicit library/chapter assignments from `book/structure.toml`. Tier 1 (Groups S1–S3) requires **zero** stochastic-integral definitions; Tier 2 (Groups S4–S7) builds full Itô calculus, Lipschitz SDEs, the Fokker–Planck SDE law, stochastic HJB verification, and $N$-player coupling.

```
Tier 1 (Zero Itô-integral definitions)
  S1 (AnalysisBase/Stochastic, 5 results) ──► S2 (PDEBase/Parabolic, 4 results)
  S3 (AnalysisBase/Stochastic, 3 results: Wiener existence via Lévy–Ciesielski + IonescuTulcea)
         │
         ▼
Tier 2 (Full Itô calculus, Lipschitz SDEs, Fokker–Planck law, N-player coupling)
  S4 (AnalysisBase/Stochastic, 5 results: Doob L² maximal + itoIntegral + Itô isometry)
         │
         ▼
  S5 (AnalysisBase/Stochastic, 4 results: 1D & R^d Itô's formula + product rule + localized Dynkin)
         │
         ▼
  S6 (AnalysisBase/Stochastic, 4 results: Lipschitz SDE existence, uniqueness, L² moments, stability)
         │
         ▼
  S7 (PDEBase/FokkerPlanck, PDEBase/Control, MFG/NPlayer, 4 results:
      SDE law solves weak Fokker–Planck; stochastic HJB verification; McKean–Vlasov; N-player chaos)
```

### Group S1 — `d`-Dimensional Euclidean Brownian Motion (`AnalysisBase`, chapter `Stochastic`, 5 results, 0 new `Spec/` defs)
- **Target module:** `lean/AnalysisBase/Stochastic/EuclideanBrownian.lean`
- **Prerequisites:** Mathlib `Probability/BrownianMotion/Basic.lean`, `Probability/Distributions/Gaussian/Multivariate.lean`, `Probability/Martingale/Basic.lean` (all in pinned Mathlib).
- **Results (compiled above):**
  1. `euclidean_brownian_continuous_and_zero`: `IsProbabilityMeasure P` and a.s. path continuity `Continuous (fun t => B t ω)` with `B 0 ω = 0` on `EuclideanSpace ℝ (Fin d)`.
  2. `euclidean_brownian_hasLaw_sub`: `B t - B s` has law `multivariateGaussian 0 (|t - s| • I_d)` (proved via `map_pi_eq_stdGaussian`, `IsPreBrownianReal.hasLaw_sub`, and coordinate independence).
  3. `euclidean_brownian_moments_sub`: `MemLp (B t - B s) p P` for all `p : ℝ≥0` (`IsGaussian.memLp_id`) and `𝔼[‖B t - B s‖²] = d · |t - s|`.
  4. `euclidean_brownian_shift`: weak Markov shift invariance and past independence in $\mathbb{R}^d$ (from `IsPreBrownianReal.shift`, `IsPreBrownianReal.indepFun_shift`, and `IsGaussianProcess.indepFun_of_covariance_inner`).
  5. `euclidean_brownian_martingale_and_quadratic`: `B` and Lévy's `‖B t‖² - d · t` are martingales for `Filtration.natural B hBm` (via `Filtration.natural_eq_comap` and `condExp_indep_eq`).

### Group S2 — Probabilistic Heat Semigroup, Dynkin Identity, and Deterministic-Drift Lax–Hopf (`PDEBase`, chapter `Parabolic`, 4 results, 0 new `Spec/` defs)
- **Target module:** `lean/PDEBase/Parabolic/BrownianHeatSemigroup.lean`
- **Prerequisites:** Group S1 + Mathlib `GaussianIntegral.lean` and `ParametricIntegral.lean`.
- **Results (compiled above):**
  1. `brownian_gaussian_convolution_eq`: `𝔼[f(x + √(2ν) B_t)]` equals convolution against `(4πνt)^(-d/2) exp(-‖y‖² / (4νt))` for $t > 0$ (via `stdGaussian_eq_map_pi_orthonormalBasis` and `gaussianReal_of_var_ne_zero`).
  2. `brownian_heat_semigroup_euclidean`: `u(t, x) = 𝔼[u₀(x + √(2ν) B_t)]` satisfies `u(0, ·) = u₀`, joint continuity on `[0, ∞) × ℝ^d`, spatial period preservation (covering $\mathbb{Z}^d$-periodic torus lifts `IsPeriodic u₀` immediately, bridging to `PARABOLIC-PLAN` Group P2's `periodicHeatKernel` by Poisson summation / lattice folding), and `∂_t u = ν Δu` for $t > 0$.
  3. `dynkin_drifted_brownian`: expectation Itô/Dynkin formula along $X_s = x + \int_t^s v(r)\,dr + \sqrt{2\nu}(B_s - B_t)$ for bounded-derivative $C^{1,2}$ test functions, proved by differentiating the Gaussian convolution in $s$ (with mollification/limit $s \downarrow t^+$) **without** stochastic integrals.
  4. `brownian_deterministic_drift_lax_hopf`: pointwise probabilistic Lax–Hopf bound $u(t, x) \le \mathbb{E}[u(T, X_T)] + \int_t^T \mathbb{E}[L(X_s, v(s)) + f(s, X_s)]\,ds$ for viscous HJB subsolutions (directly formalizing GPS 2016 `super-April2015.tex:992–995` for $v \equiv 0$ and deterministic open-loop controls).

### Group S3 — Constructive Existence of Brownian Motion and Hölder Modulus (`AnalysisBase`, chapter `Stochastic`, 3 results, 0 new `Spec/` defs)
- **Target module:** `lean/AnalysisBase/Stochastic/BrownianExistence.lean`
- **Prerequisites:** Mathlib `Probability/Kernel/IonescuTulcea/Traj.lean`, `Probability/BrownianMotion/Basic.lean`, `Probability/Process/Kolmogorov.lean`.
- **Design insight:** Mathlib `v4.35.0` lacks uncountable Kolmogorov extension and Kolmogorov–Chentsov, so `IsBrownianReal` currently has no existence witness in Mathlib. Instead of proving general Kolmogorov–Chentsov first, Lévy–Ciesielski's Haar/Schauder wavelet expansion over an i.i.d. $\mathcal{N}(0, 1)$ sequence on $\Omega = \mathbb{R}^{\mathbb{N}}$ (built via `ProbabilityTheory.Kernel.traj` on constant kernel `gaussianReal 0 1`) converges uniformly on `[0, 1]` by Borel–Cantelli + Gaussian tail bounds, patches across `[k, k+1]` to `ℝ≥0`, and satisfies `IsGaussianProcess.isPreBrownianReal_of_covariance` by $L^2([0, T])$ Parseval!
- **Results:**
  1. `exists_isBrownianReal`: `∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P ∧ (∀ t, StronglyMeasurable (B t)) ∧ IsBrownianReal B P`.
  2. `exists_euclidean_brownian`: `d`-dimensional existence on a finite product `(Fin d → Ω)` with mutually independent coordinates (`iIndepFun`) and `StronglyMeasurable` evaluations.
  3. `euclidean_brownian_isKolmogorovProcess`: `IsKolmogorovProcess B P 4 2 M` (fourth-moment bound $\mathbb{E}[\|B_t - B_s\|^4] = d(d+2)|t - s|^2$).

### Group S4 — Continuous-Time `L²` Maximal Inequality and Itô Stochastic Integral (`AnalysisBase`, chapter `Stochastic`, 5 results, **1 unavoidable `Spec/` def**)
- **Target modules:** `lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean` + `lean/AnalysisBase/Stochastic/ItoIntegral.lean`
- **Replaced by ruling ST2 (section 0).** The definition proposed here was `AnalysisBase.Stochastic.itoIntegral` (constructing the continuous-path $L^2$-martingale stochastic integral $\int_0^t G_s\,dB_s$ on $[0, T]$ for `IsStronglyProgressive` integrands $G \in L^2(\Omega \times [0, T]; \mathbb{R}^{n \times d})$ with respect to an admissible filtration `𝓕` for which `B` is adapted and has `𝓕`-independent increments).
- **Results:**
  1. `continuous_martingale_doob_l2_maximal`: $\mathbb{E}[\sup_{t \in [0, T]} \|M_t\|^2] \le 4\,\mathbb{E}[\|M_T\|^2]$ for sample-continuous $L^2$ martingales (proved via dyadic rationals + Mathlib's discrete `maximal_ineq` / `Submartingale.pos` + monotone convergence).
  2. `elementary_ito_isometry_and_martingale`: algebraic definition, linearity, martingale property, and exact Itô isometry $\mathbb{E}[\|\int_0^T G_s\,dB_s\|^2] = \mathbb{E}\int_0^T \|G_s\|_F^2\,ds$ for simple step integrands.
  3. `progressive_l2_approx_by_elementary`: density of bounded elementary step processes in `IsStronglyProgressive` $L^2(\Omega \times [0, T])$ processes (by time-averaging / mollification and finite-partition projection).
  4. `itoIntegral_isometry_and_maximal`: `itoIntegral` is linear, has a.s. continuous paths on `[0, T]`, satisfies $\mathbb{E}[\|\int_0^t G_s\,dB_s\|^2] = \int_0^t \mathbb{E}[\|G_s\|_F^2]\,ds$, and satisfies $\mathbb{E}[\sup_{t \le T} \|\int_0^t G_s\,dB_s\|^2] \le 4 \int_0^T \mathbb{E}[\|G_s\|_F^2]\,ds$.
  5. `itoIntegral_martingale_and_stopped`: `t ↦ itoIntegral 𝓕 B G t` is an `𝓕`-martingale on `[0, T]`, vanishes on `{ω | ∀ s ≤ t, G s ω = 0}` (localization compatibility), and satisfies $\mathbb{E}[\int_s^t G_r\,dB_r \mid \mathcal{F}_s] = 0$.

### Group S5 — Multidimensional Itô's Formula (`AnalysisBase`, chapter `Stochastic`, 4 results, 0 new `Spec/` defs beyond `itoIntegral`)
- **Target module:** `lean/AnalysisBase/Stochastic/ItoFormula.lean`
- **Prerequisites:** Group S4 (`MR2001996` Ch. 4).
- **Results:**
  1. `ito_formula_brownian_1d`: for $f \in C^2(\mathbb{R})$ with polynomial/bounded derivatives (or localized by `hittingAfter` on `Metric.closedBall 0 R`), $f(B_t) - f(0) = \int_0^t f'(B_s)\,dB_s + \frac{1}{2}\int_0^t f''(B_s)\,ds$ a.s.
  2. `ito_product_rule`: stochastic integration by parts $X_t \cdot Y_t - X_0 \cdot Y_0 = \int_0^t X_s \cdot dY_s + \int_0^t Y_s \cdot dX_s + \int_0^t \operatorname{tr}(\sigma^X_s (\sigma^Y_s)^\top)\,ds$ for continuous Itô processes.
  3. `ito_formula_multidimensional`: for a continuous Itô process $X_t = X_0 + \int_0^t b_s\,ds + \int_0^t \sigma_s\,dB_s$ in $\mathbb{R}^n$ ($b \in L^1_t$ a.s. or $L^2_{\omega, t}$, $\sigma \in L^2_{\omega, t}$) and $u \in C^{1,2}([0, T] \times \mathbb{R}^n)$:
     $$u(t, X_t) - u(0, X_0) = \int_0^t \bigl(\partial_s u(s, X_s) + \langle \nabla_x u(s, X_s), b_s\rangle + \tfrac{1}{2}\operatorname{tr}(\sigma_s \sigma_s^\top D^2_x u(s, X_s))\bigr)\,ds + \int_0^t \nabla_x u(s, X_s)^\top \sigma_s\,dB_s \quad \text{a.s.}$$
  4. `ito_dynkin_expectation_stopped`: under boundedness of $\nabla_x u(s, X_s)^\top \sigma_s$ in $L^2(\Omega \times [0, T])$ (satisfied automatically on $\mathbb{T}^d$ for smooth periodic $u$ and $L^2$ diffusion $\sigma$, or after stopping at exit of a ball), the stochastic integral has zero expectation, yielding the general variable-coefficient Dynkin identity.

### Group S6 — Lipschitz Itô SDEs: Existence, Uniqueness, Moments, and Stability (`AnalysisBase`, chapter `Stochastic`, 4 results, 0 new `Spec/` defs)
- **Target module:** `lean/AnalysisBase/Stochastic/LipschitzSDE.lean`
- **Prerequisites:** Group S4 + `AnalysisBase.TimeSpaces.gronwall_integral_le` (`ODE-PICARD`) + Mathlib `ContractingWith.exists_fixedPoint` (`MR2001996` Thm 5.2.1).
- **Results:**
  1. `sde_picard_contraction`: on the Banach space of `𝓕`-progressively measurable continuous processes equipped with the weighted norm $\|X\|_\lambda^2 := \mathbb{E}[\sup_{t \in [0, T]} e^{-2\lambda t}\|X_t\|^2]$, the Itô Picard map $\Phi(X)_t = \xi + \int_0^t b(s, X_s)\,ds + \int_0^t \sigma(s, X_s)\,dB_s$ is a strict contraction for large $\lambda > 0$ under spatial Lipschitz continuity $\|b(t, x) - b(t, y)\| + \|\sigma(t, x) - \sigma(t, y)\|_F \le K\|x - y\|$ and linear growth $\|b(t, 0)\| + \|\sigma(t, 0)\|_F \le K$.
  2. `sde_lipschitz_exists_strong`: strong existence of an `𝓕`-adapted a.s. continuous solution $X$ on $[0, T]$ for any $\mathcal{F}_0$-measurable initial state $\xi \in L^2(P; \mathbb{R}^d)$.
  3. `sde_lipschitz_pathwise_unique`: pathwise uniqueness ($P(\forall t \in [0, T],\, X_t = Y_t) = 1$) via Doob's $L^2$ maximal inequality + `gronwall_integral_le` (with localization to remove global $L^2$ assumptions on $X, Y$).
  4. `sde_lipschitz_l2_moment_and_stability`: quantitative bound $\mathbb{E}[\sup_{t \le T} \|X_t\|^2] \le C_{K, T}(1 + \mathbb{E}[\|\xi\|^2])$ and stability $\mathbb{E}[\sup_{t \le T} \|X_t - \tilde{X}_t\|^2] \le C_{K, T}\bigl(\mathbb{E}[\|\xi - \tilde{\xi}\|^2] + \int_0^T \mathbb{E}[\|b(s, X_s) - \tilde{b}(s, X_s)\|^2 + \|\sigma(s, X_s) - \tilde{\sigma}(s, X_s)\|_F^2]\,ds\bigr)$.

### Group S7 — Fokker–Planck SDE Law, Stochastic HJB Verification, and `N`-Player Coupling (`PDEBase` chapters `FokkerPlanck` & `Control`; `MFG` chapter `NPlayer`, 4 results)
- **Target modules:** `lean/PDEBase/FokkerPlanck/SDELaw.lean`, `lean/PDEBase/Control/StochasticVerification.lean`, `lean/MFG/NPlayer/PropagationOfChaos.lean`
- **Prerequisites:** Groups S5–S6 + `PDEBase/Control` Group C1 (`Fleming2006`, `carmona2018probabilistic`, `Sz`).
- **Results:**
  1. `sde_law_solves_weak_fokker_planck` (`PDEBase/FokkerPlanck`, `book.md` line 93): for any Itô SDE solution $dX_t = b(t, X_t)\,dt + \sigma(t, X_t)\,dB_t$, the marginal probability measures $\mu_t := P.\text{map}(X_t)$ satisfy the weak forward Fokker–Planck equation
     $$\int_{\mathbb{R}^d} \varphi(T, x)\,d\mu_T(x) - \int_{\mathbb{R}^d} \varphi(0, x)\,d\mu_0(x) = \int_0^T \int_{\mathbb{R}^d} \Bigl(\partial_t \varphi + \langle b, \nabla_x \varphi\rangle + \tfrac{1}{2}\operatorname{tr}(\sigma\sigma^\top D^2_x \varphi)\Bigr)(t, x)\,d\mu_t(x)\,dt$$
     for all bounded-derivative $\varphi \in C^{1,2}([0, T] \times \mathbb{R}^d)$ (including all $C^{1,2}$ $\mathbb{Z}^d$-periodic test functions on $\mathbb{T}^d$, recovering torus Fokker–Planck evolution on `UnitAddTorus (Fin d)` via quotient pushforward).
  2. `stochastic_hjb_verification` (`PDEBase/Control`, `book.md` line 83): Fleming–Soner classical verification theorem on $[0, T] \times \mathbb{R}^d$ (and $\mathbb{T}^d$) for $dX_s = \mathbf{v}_s\,ds + \sqrt{2\nu}\,dB_s$ with progressive $L^2$ controls $\mathbf{v}$: if $u$ solves $-\partial_t u + H(t, x, \nabla u) - \nu \Delta u = f(t, x)$, $u(T, \cdot) = u_T$, then $u(t, x) \le J(t, x; \mathbf{v})$ for every admissible $\mathbf{v}$, with equality at the closed-loop optimal feedback $\mathbf{v}^*_s = -D_p H(s, X^*_s, \nabla u(s, X^*_s))$ when $-D_p H(s, \cdot, \nabla u(s, \cdot))$ is Lipschitz.
  3. `classical_mfg_mckean_vlasov_consistency` (`MFG/NPlayer`): for a classical viscous MFG pair $(u, m)$ on $[0, T] \times \mathbb{T}^d$ with smooth $u$, the law of the closed-loop optimal trajectory $dX^*_t = -D_p H(t, X^*_t, \nabla u(t, X^*_t))\,dt + \sqrt{2\nu}\,dB_t$ with $X^*_0 \sim m_0\,dx$ solves the same linear Fokker–Planck equation as $m$ and hence coincides with $m(t, \cdot)\,dx$ by parabolic uniqueness (`PARABOLIC-PLAN` Group P1).
  4. `nplayer_synchronous_coupling_chaos` (`MFG/NPlayer`, `book.md` line 128): Sznitman (`Sz`) synchronous-Brownian coupling estimate for $N$ exchangeable diffusions $dX^{i,N}_t = b(t, X^{i,N}_t, \mu^N_t)\,dt + \sqrt{2\nu}\,dB^i_t$ ($\mu^N_t = \frac{1}{N}\sum_{j=1}^N \delta_{X^{j,N}_t}$) against i.i.d. McKean–Vlasov copies $\bar{X}^i_t$ under Wasserstein-2 Lipschitz drift, bounding $\max_i \mathbb{E}[\sup_{t \le T} \|X^{i,N}_t - \bar{X}^i_t\|^2]$ in terms of $\int_0^T \mathbb{E}[W_2^2(\bar{\mu}^N_t, \mu_t)]\,dt$.

---

## 5. Imprecisions and Notation Issues in Sources (Noted Neutrally for the Owner)

1. **Time-reversed Brownian differential $dW_{t-s}$ with terminal data $\mathbf{x}(t) = x$ in GPS 2015 (`cpde_final.tex`, lines 2348–2359):**
   - In Section 15 (`cpde_final.tex:2339–2359`), $w = \ln m$ solves the *forward* parabolic PDE $w_t = \operatorname{div}(D_p H) + D_p H \cdot Dw + |Dw|^2 + \Delta w$ (`eq:logm`). Lines 2348–2359 motivate `lhw` by writing a supremum over bounded progressively measurable controls $\mathbf{v}$ on $[0, t]$ subject to
     $$d\mathbf{x} = \mathbf{v}\,ds + \sqrt{2}\,dW_{t-s}, \qquad \mathbf{x}(t) = x.$$
   - Taken literally on forward time $s \in [0, t]$, prescribing the *terminal* state $\mathbf{x}(t) = x$ for a forward stochastic integral against time-reversed Brownian motion is non-standard as an adapted forward Itô SDE. Reversing time via $\tau = t - s \in [0, t]$ and $\tilde{\mathbf{x}}(\tau) = \mathbf{x}(t - \tau)$ gives a standard forward SDE $d\tilde{\mathbf{x}}(\tau) = -\tilde{\mathbf{v}}(\tau)\,d\tau + \sqrt{2}\,d\tilde{W}_\tau$ with initial state $\tilde{\mathbf{x}}(0) = x$. Because lines 2348–2359 are motivational only, no formalization needs this SDE.
2. **Unproved step from stochastic control motivation to `lhw` with singular terminal data $\zeta(x, y, t) = \delta_x(y)$ (`cpde_final.tex`, lines 2361–2373):**
   - Unlike Proposition 4.1 (`plb`, lines 634–669), which is stated for smooth initial density $\zeta_0$ and proved by PDE integration by parts, equation `lhw` (lines 2362–2373) is stated without proof ("This implies the following Lax-Hopf estimate") for a solution $\zeta$ of $\zeta_s + \Delta \zeta = \operatorname{div}(b\zeta)$ (`dlaw`) with Dirac terminal data $\zeta(x, y, t) = \delta_x(y)$.
   - In Lean, both stochastic control and measure-valued terminal data are unnecessary here: completing the square $(D_p H - b)\cdot Dw + |Dw|^2 \ge -\frac{1}{4}|b - D_p H|^2$ makes $w$ a classical supersolution of $w_s - \Delta w - b \cdot Dw \ge \operatorname{div}(D_p H) - \frac{1}{4}|b - D_p H|^2$; testing against smooth positive $\zeta_\eta(\cdot, t) \rightharpoonup \delta_x$ (or applying Duhamel directly when $b = 0$, the **only** case used in Corollary `imphk` at lines 2375–2397) yields `lhw` / `atron` cleanly.
3. **Title vs. proof mismatch and commented-out Brownian draft in GPS 2016 (`super-April2015.tex`, lines 521, 535–555, 980–1010):**
   - Proposition 3.1 (`super-April2015.tex:535`) is titled `[Stochastic Lax-Hopf estimate]`, although its statement (`plb`/`lhe2`) is purely PDE-theoretic and its proof in GPS 2015 (`cpde_final.tex:655–669`) uses deterministic integration by parts. Lines 980–1010 of `super-April2015.tex` retain a commented-out (`%`) Brownian-motion proof of a mixed-norm $u$ bound (`\bx(t) = x + \sqrt{2}(W_t - W_\tau)`); Group S2's `brownian_deterministic_drift_lax_hopf` shows how that exact argument can also be formalized rigorously without Itô integrals if desired for book exposition.
   - Minor display slips in the same passages: missing differential $dy$ in the terminal spatial integrals at `cpde_final.tex:652`, `cpde_final.tex:2365`, and `super-April2015.tex:553`; an unmatched opening parenthesis `\Big[(w(\bx(0), 0)` at `cpde_final.tex:2349–2352`; and $\phi \in \mathcal{C}_c^\infty(\mathbb{T}^d)$ where space-time test functions on $[0, T] \times \mathbb{T}^d$ are meant in the weak Fokker–Planck display at `super-April2015.tex:521`.
4. **Mathlib `v4.35.0` `IsBrownianReal` existence gap (vacuity guard for challenge statements):**
   - `Mathlib/Probability/BrownianMotion/GaussianProjectiveFamily.lean` (lines 25–26) and `Basic.lean` (lines 72–74) note that Mathlib `v4.35.0` defines `IsPreBrownianReal` and `IsBrownianReal` before Kolmogorov's extension and continuous-modification theorems have landed upstream. Until Group S3 (`exists_isBrownianReal`) is proved in `AnalysisBase/Stochastic/`, any corollary that eliminates `B` altogether (e.g., deducing a purely deterministic PDE property from Group S2) must invoke Group S3's witness so that no hypothesis `hB : IsBrownianReal ...` is left uninstantiated.
