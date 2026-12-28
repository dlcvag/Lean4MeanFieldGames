<!-- Written by a Claude research agent on 5 November 2026 from the GitHub repositories, without building them. Items marked "inferred" weren't read directly. Reference material, not instructions. -->

# Survey of 14 public Lean 4 repositories: reusable probability / stochastic / analysis foundations

Scope: general theory underneath the papers, for porting into Lean4MFG (chapters Lp, FunctionalAnalysis,
Sobolev, Holder, Transport, Stochastic, Elliptic, Parabolic, FokkerPlanck, ...).
Method: GitHub trees, READMEs, `lakefile.lean`/`lake-manifest.json`, and docstrings of sampled files (via `gh api`, plus sparse
clones of MarkovProcess, BKARForestFormula, GMCExplicitDelta and selected directories of Superdiffusion, subdiffusive-process and
RegularityStructures into `scratchpad/ext/`). Nothing was built. Statements marked **(inferred)** were not read directly.
No instruction-like text addressed to an agent was found in any README, comment or file.
Line counts are `wc -l` for the directories I cloned, otherwise bytes/38 (inferred, order of magnitude).

## 0. Facts that shape everything

* **Common authorship.** All repos are Apache-2.0 and are written by (or with) Scott Armstrong (`scottnarmstrong`); `nitromannitol`
  = the account that hosts subdiffusive-process and FPP-variance (CITATION.cff lists Armstrong, Bou-Rabee, Kuusi). The papers'
  authors are Armstrong, Bou-Rabee, Kuusi, Loher and others. The header credit in files is "Scott Armstrong" (sometimes "and Ahmed
  Bou-Rabee", "and Amelie Loher"). Several files credit upstream sources inside docstrings (see "Attribution" notes below).
* **Dependency graph (from `lake-manifest.json`).**
  * `MarkovProcess` -> Mathlib only.
  * `Superdiffusion`, `SuperdiffusionCLT`, `subdiffusive-process` -> Mathlib + **CoarseGraining** (Armstrong-Kuusi homogenization
    library, module name `Homogenization`; NOT in the list I was given) + **MarkovProcess**.
  * `ASDExplicitGamma` -> Superdiffusion (and transitively CoarseGraining, MarkovProcess).
  * `GMCExplicitDelta` -> subdiffusive-process (and transitively CoarseGraining, MarkovProcess).
  * `RegularityStructures`, `FPP-variance`, `Critical2DKPZ`, `DOZZ`, `Frohlich-Spencer`, `balaban-lean`, `elboim-sly`,
    `BKARForestFormula` -> Mathlib only (self-contained, so their general parts are duplicated rather than shared).
  So the Sobolev/Hölder/elliptic material in Superdiffusion*, subdiffusive-process lives on top of `Homogenization` carriers
  (`H1Function`, `TriadicCube`, `normalizedCubeMeasure`, ...), and porting it means porting or bridging CoarseGraining as well.
* **Lean module system.** Every file uses `module` / `public import` / `@[expose] public section`. Our `lean/` uses plain
  `import Mathlib` (AGENTS.md), so each ported file needs mechanical rewriting of headers.
* **Toolchains.** Lean `v4.35.0-rc2` for 11 repos; `v4.35.0` for MarkovProcess and elboim-sly (matches our store `v4.35.0-56a0...`);
  `v4.33.0` for BKARForestFormula. rc2 -> release should be a small delta (inferred).
* **Hygiene claims (READMEs, not re-verified by me):** no `sorry`, only `propext/Classical.choice/Quot.sound` for all except
  balaban-lean (unfinished: 2 registered `sorry` placeholders for its two main theorems). Comparator "Audit/" directories contain
  one intentional statement-level `sorry` (a challenge) per target. A grep of MarkovProcess for `sorry` found only the two `Audit/*/Challenge.lean`.
  In Superdiffusion the grep hit `Algsuperdiff.lean`/`Section3.lean` only (inferred: comments).
  Metaprogramming (our rule: no `elab/macro/syntax/run_cmd`, `import Lean`) was **not** checked; ported files must be screened with `mfg.py check`.
* **Mathlib (v4.35.0 store) already has**: `gaussianReal`, Gaussian processes/`HasGaussianLaw`, `IsPreBrownianReal`/`IsBrownianReal`
  (`Probability/BrownianMotion/Basic.lean`; definitions + weak Markov + Gaussian characterisation, **no existence of continuous BM**),
  `Probability/Process/Kolmogorov.lean` (only the *definition* of the Kolmogorov condition; no Kolmogorov-Chentsov theorem),
  `Probability/Kernel/IonescuTulcea`, martingales incl. optional stopping/sampling/upcrossing, stopping times, `Process/Filtration`,
  `Measure/Prokhorov.lean` + `LevyProkhorovMetric.lean` (tightness; sequential Prokhorov), `Distributions/Gaussian/Fernique`, Poisson
  *distribution* (not Poisson point processes), CLT, strong law, Fourier/Schwartz/tempered distributions, `Analysis/Distribution/Sobolev.lean`.
  Mathlib has **no** (by grep): Efron-Stein / entropy method / Herbst / McDiarmid / Freedman, Poisson point processes, C0-semigroup
  generator theory (Hille-Yosida, Trotter-Kato), Feller processes, Dirichlet forms, Malliavin calculus / isonormal Wiener chaos,
  Besov spaces, pointwise (Birkhoff) ergodic theorem, Skorokhod representation, Ehrhard inequality, Bochner-Schwartz, Ito calculus.
* **Our library (`lean/AnalysisBase`, 88 files)** has Lp, FunctionalAnalysis (Riesz, reflexivity, weak convergence), Sobolev on
  torus/box/cylinder (incl. Fourier, Poincare, Rellich on cylinder), Domains, Convex, Monotone, BoundedVariation.
  Grep finds **nothing** on Gaussian, Brownian, heat kernel/semigroup, Orlicz, Prokhorov, Markov, martingale, Dirichlet form, Besov,
  Hille-Yosida, Calderon-Zygmund. So every stochastic block below has zero overlap; only torus Sobolev/Poincare overlap with a few T^3 files.

---

## 1. scottnarmstrong/MarkovProcess  (the single most reusable repo)

1. **Result:** from a sub-Markov (Feller, Kolmogorov-moment) transition semigroup on a locally compact Polish space, construction and
   uniqueness of the continuous-path Markov process, strong Markov property, killed processes/minimal resolvent, Dynkin's formula,
   Feynman-Kac; heat semigroup => Brownian motion. 260 Lean files, 2.4 MB, **47,975 lines** (251 modules). Lean v4.35.0, Mathlib v4.35.0.
   Header: `Copyright (c) 2026 Scott Armstrong ... Authors: Scott Armstrong`. No `sorry`/axiom in library (grep: only the 2 Audit challenges).
2. **Modules (lines)** under `MarkovProcess/`:
   * `Kernel/` (5,257): `SubMarkovKernelSemigroup`, `IsConservative`, `IsFellerKernelSemigroup`, `HasKolmogorovMoments`, `C0`.
   * `Semigroup/` (3,920): `StronglyContinuousContractionSemigroup`, generator + closedness + uniqueness, resolvent, `ContractiveResolvent`,
     **generation from resolvent (Hille-Yosida direction)** (`Generation`, `generatedSemigroup`, `YosidaApproximation`),
     **Trotter-Kato** (`TrotterKato`), Duhamel, orbit product rule.
   * `Continuity/` (3,155): Kolmogorov-Chentsov via dyadic chaining (`DyadicChaining`, `DyadicIncrements`, `PathModulus`, `PathTightness`),
     global continuous modification (`GlobalDyadicFloorModification`).
   * `DenseTime/` (2,207), `FiniteTime/` (2,636), `Parameterized/` (2,629): finite-dim laws, trajectory on countable dense time (Ionescu-Tulcea),
     measurable parametrization by a parameter (annealed laws).
   * `Path/` (2,735): `ContinuousPath = C(NNReal, alpha)` Polish, filtration, exit times, stopping-time dyadic ceilings, `Path.OptionalStopping`.
   * `Trajectory/` (10,110): main theorem `IsFellerKernelSemigroup.existsUnique_continuousProcess_of_hasKolmogorovMoments`
     (`Main.lean`); **strong Markov** (`FellerStoppingRestart`: `continuousPathTrajectory_restrict_map_shift_stoppingTime`,
     `FellerStoppingConditional`: `..._condExp_shift_stoppingTime`, `StoppingLtTop`); Dynkin formula/martingale/stopping
     (`Dynkin`, `DynkinMartingale`, `DynkinStopping`: `integral_dynkinProcess_stoppingTime`); exit laws, expected exit time, exit-time Laplace;
     Feynman-Kac functional/semigroup/resolvent; harmonic & Poisson representation; weak convergence of Feller processes
     (`WeakConvergence`: `tendsto_pathLaw`, uses tightness); starting-point continuity; equivariance.
   * `Killed/` (4,281), `Lifetime/` (1,489): process killed at exit of an open set, killed semigroup/resolvent, minimal-resolvent gluing along exhaustions.
   * `Restart/` (2,412): rational/stopping-time restart (Markov property machinery).
   * `Feller/` (2,241): continuity of finite-dimensional laws in times/starting points.
   * `Examples/` (3,018): heat semigroup on R and on a Euclidean space => `brownianMotion` (law identified, Gaussian generator = (1/2) Laplacian,
     `tendstoUniformly_gaussianAverage_sub_div`); drift; identity. Plus `Analysis/PaleyZygmund`.
   * `Audit/BrownianMotion`, `Audit/ContinuousMarkovProcess`: Mathlib-only statements of the main results.
3. **Verdicts**
   * Feller/Markov process construction + strong Markov: **HIGH**, chapter Stochastic (and FokkerPlanck/Parabolic via semigroups).
     No Mathlib overlap beyond Ionescu-Tulcea and `IsPreBrownianReal`; nothing in our library. Self-contained (Mathlib only).
   * Kolmogorov-Chentsov + modulus + tightness (`Continuity/`): **HIGH** (Mathlib has only the definition).
   * C0-semigroup theory (generator, resolvent, Hille-Yosida generation, Trotter-Kato, Yosida): **HIGH**, chapter FunctionalAnalysis / Parabolic. Could be ported independently of the process theory (~3.9k lines, Mathlib only).
   * Dynkin / Feynman-Kac / exit time / killed process / minimal resolvent: **HIGH-MEDIUM**, Stochastic -> Elliptic (probabilistic representation of Dirichlet problems).
   * Heat semigroup => Brownian motion example: **HIGH** (short, gives BM existence in Mathlib's `IsBrownianReal` form; the Audit challenge is a ready statement).
   * Parameterized (random-environment) processes: medium/low (needed by the three AKK papers only).
4. **Duplication:** upstream for Superdiffusion, SuperdiffusionCLT, subdiffusive-process (they import it, not copy it). Brownian-motion existence is also proved
   independently in elboim-sly (Levy-Ciesielski) and re-derived partly in DOZZ; Kolmogorov-Chentsov also in RegularityStructures and DOZZ. MarkovProcess is the best version of the Feller/Markov block.
   Docs: `MODULES.md`, `docs/CONSUMER_GUIDE.md`, `docs/ROADMAP.md`.

---

## 2. scottnarmstrong/RegularityStructures

1. **Result:** Hairer's convergence of the renormalised dynamical Phi^4_3 model on T^3 (Thm 1.15 of Hai14) with Hoshino's semigroup
   reconstruction/Schauder theory and Mourrat-Weber / Moinat-Weber global dynamics. 3,072 Lean files, 17.3 MB, Lean v4.35.0-rc2.
   Header: `Copyright (c) 2026 Scott Armstrong ... Authors: Scott Armstrong`. README: no `sorry`, standard axioms only. Mathlib only.
2. **General modules** (`RegularityStructures/...`, line counts from my sparse clone):
   * `Probability/` (33,689 lines total; the general part):
     * Gaussian toolbox (4,169): `GaussianPoincare*` (Poincare inequality for Gaussian measures via Stein solution, 1-D and N-D, `GaussianPoincareN`),
       `GaussianStein` (`gaussianSteinSolution`), `GaussianTail`, `GaussianMoments`, `Isserlis` (4th-moment Wick), `GaussianVector`,
       `GaussianSequence`, `GaussianPolynomial*`, `GaussianIBP`.
     * `Isonormal`, `WhiteNoise`, `WhiteNoiseExists` (isonormal Gaussian map on a separable Hilbert space; white noise existence), `SpaceTimeMeasure`.
     * Cylindrical **Malliavin calculus** (`MalliavinClosure*`, 6,123 lines): derivative closability, duality, divergence, Gaussian IBP, `LpSpectralGap*` (L^p spectral gap iteration).
     * **Kolmogorov-Chentsov** (`KolmogorovChentsov*`, 2,062 lines): `exists_kolmogorov_chentsov_modification` (complete metric space E, unit interval, Hölder modification with
       explicit constant, moment hypothesis stated with `lintegral`), sup-norm/tail versions, `KolmogorovChentsovHolderBesov`.
     * `ModelKolmogorov*` (18,986 lines): paper-specific (models of regularity structures).
   * `Torus/` (9,046): heat kernel on T^3 (`gaussKernel`, `heatKernel`, `heatSemigroup`, `massiveHeatKernel`), kernel bounds (`KernelBounds*`, 3,725),
     **Hölder-Besov spaces of negative order** defined by the heat-semigroup norm and shown equivalent to Littlewood-Paley/Fourier norms (`HolderBesov*`, 2,767),
     Kolmogorov criterion in Hölder-Besov (`KolmogorovHolderBesov*`). Dimension 3 is hard-wired (`Torus3`, `Fin 3 -> R`).
   * `PDE/` (3,336): `IsMildSolution`, Duhamel, `exists_isMildSolution` (Picard in a weighted sup norm, globally Lipschitz G), uniqueness via Gronwall,
     parabolic **maximum principle** (`lt_of_maxPrinciple`), heat semigroup property `heatOp_heatOp`, smooth-density and regularity of mild solutions. All on T^3 with values in a Banach space E.
   * `Analysis/` (19,340): `Heat/` (heat-kernel decomposition, Schauder estimates for the heat kernel: `Heat/Schauder/*`), `Parabolic/` (scaled test functions, regularising decomposition),
     `Semigroup/` ("regularising semigroup" abstraction, Q-distributions, germs, pairing; Hoshino's setting, general kernels `Q_t(x,y)` on a measure space with moment bounds),
     `Kernel/` (generator identities, Gaussian block envelopes).
   * `Abstract/` (2.6 MB, ~68k lines inferred) regularity structures; `BPHZ`, `Phi43`, `GlobalPhi43`: paper-specific.
3. **Verdicts**
   * Gaussian Poincare + Stein + Isserlis + isonormal/white noise: **HIGH** (Stochastic). Mathlib has none. ~5k lines.
   * Kolmogorov-Chentsov (unit interval, general complete metric target): **HIGH** (Stochastic); overlaps MarkovProcess `Continuity/` (see duplication).
   * Cylindrical Malliavin calculus + L^p spectral gap: **MEDIUM** (needs more than MFG usually asks; future common-noise MFG).
   * Heat kernel + mild solutions + max principle + Hölder-Besov on T^3: **MEDIUM-HIGH** for Parabolic, but fixed to d = 3 and E-valued continuous functions; would need
     generalisation to T^d (not just a port). Overlaps our torus Sobolev (TorusFourier etc.) only in setting.
   * Q-distribution / regularising-semigroup framework: **MEDIUM** (negative-regularity spaces without Fourier analysis, general measure space).
   * Regularity structures proper, Phi^4_3: **LOW/paper-specific**.
4. **Duplication:** KC theorem and Gaussian/isonormal: MarkovProcess (KC), elboim-sly (BM via Levy-Ciesielski), DOZZ (`GaussianFields/WhiteNoise`: Isonormal, Haar basis; KC "adapted from Degenne et al. brownian-motion").

---

## 3. scottnarmstrong/Superdiffusion

1. **Result:** Armstrong-Bou-Rabee-Kuusi, superdiffusion and anomalous regularization in self-similar random incompressible flows (arXiv:2601.22142): superdiffusivity,
   generator renormalization, anomalous regularity. 2,168 files, 29.8 MB, Lean v4.35.0-rc2. Header: `Copyright (c) 2026 Scott Armstrong ... Authors: Scott Armstrong`, present in ~half of the
   268 files I sampled (the rest have only the `module` line). No `sorry` in library per README; depends on **CoarseGraining** and **MarkovProcess**; the Gaussian example model `ABKModel d` is intentionally not constructed.
2. **General modules** (my sparse clone): `Algsuperdiff/StochasticProcess/Common/` = **48,839 lines**, README says nothing in it refers to the random model:
   * `DivergenceForm/` (~14k lines inferred from 62 files + `WholeSpace/` 95 files + `Decay/` 26 files): weak solutions of `-div((nu I + k) grad u)` on cubes and the whole space with bounded measurable uniformly elliptic coefficient
     and antisymmetric part in W^{1,inf} (drift-diffusion operators with divergence-free drift); resolvent and semigroup on L^2, L^inf, C0; weak sub/supersolutions, weak maximum principle,
     positivity, penalization (exterior), minimal resolvent via exhaustion by cubes, exponential decay estimates giving C0 -> C0.
   * `Regularity/` : De Giorgi (incl. a 2-D recurrence), Caccioppoli, Campanato characterization of Hölder continuity (`Campanato/`), coefficient-freezing comparison (`Freezing/`, interior and boundary reflection), `Ported/` small-contrast Schauder chain.
   * `Semigroup/` (Laplace transform between semigroup and resolvent), `FunctionalAnalysis/` (density of compact support).
   * `Algsuperdiff/Section5/Field/WholeSpace*` (~100 files): whole-space Feller process of the divergence-form operator over `MarkovProcess`, exit-time PDE identification, mean-value formulas (the stochastic <-> elliptic bridge).
   * `Algsuperdiff/Probability/` (4,325 lines): Cesaro averages, geometric sums, Gaussian-maximum with one-sided tails, sub-Gaussian => L^2, stationary projection; `Process/` (2,446): exit-time chaining and tails. Mostly model-specific.
3. **Verdicts**
   * Divergence-form operator theory with bounded measurable coefficients (weak solutions -> resolvent -> Feller semigroup, De Giorgi, Campanato-Hölder, Schauder by freezing): **HIGH** for Elliptic / Parabolic / FokkerPlanck
     (adjoint of drift-diffusion), but it sits on `Homogenization` function-space carriers (69 files import `Homogenization`, 38 import `MarkovProcess`), so cost = porting CoarseGraining's cube/Sobolev vocabulary too.
   * Probability/Process/Assumptions/Section3-5: **LOW/paper-specific**.
4. **Duplication:** the cube/Campanato/De Giorgi chain recurs in subdiffusive-process (`Sobolev`, `EllipticRegularity`, `MeyersRegularity`) and SuperdiffusionCLT (`Sobolev`, `AKHC61`). Superdiffusion has the cleanest isolated version
   (`StochasticProcess/Common`, "stated for a general coefficient field").

---

## 4. scottnarmstrong/SuperdiffusionCLT

1. **Result:** Armstrong-Bou-Rabee-Kuusi, superdiffusive CLT for a Brownian particle in a critically correlated divergence-free random drift (Invent. Math.): Theorems A (quenched invariance principle `Frozen.Section8.theoremA`),
   B (quantitative homogenization), C/D (large-scale C^{0,gamma}, C^{1,gamma}), Thm 5.1. 1,984 files, 27.9 MB, v4.35.0-rc2. Header: Scott Armstrong (as Superdiffusion). No `sorry`; the log-correlated Gaussian example (App. A) is not formalized;
   one cited input is an explicitly named external hypothesis in an Orlicz file (docstring: `ext.AKMBook.triangle.sigma.at.least.one`, "not proved here"). Depends on CoarseGraining + MarkovProcess.
2. **General-ish modules:** `Sobolev/` (6 files, 127 KB: `OperatorInterpolation` = real K-method between interpolation endpoints; `DirichletW2pDivergence` = divergence-form W^{2,p} Dirichlet estimate on a cube via Calderon-Zygmund from CoarseGraining;
   `CubeSmoothDensity*`, `ResponseHalfInterpolation`), `Probability/Orlicz*` (O_{Gamma_sigma} moments, triangle, product, power, interpolation), `Probability/Stationary*`/`Realization*` (stationary-realization of random fields; ~300 KB),
   `AKHC61/` (79 files, 1.4 MB: high-contrast homogenization input, paper-specific).
3. **Verdicts:** Orlicz tail calculus (O_Psi(A) bounds, sums, products): **MEDIUM** (Transport/Stochastic concentration; but upstream copy is in CoarseGraining `IndependentSums.IsBigO` and subdiffusive-process has another copy);
   interpolation and W^{2,p} divergence estimates: **MEDIUM** (Sobolev/Elliptic, depends on CoarseGraining); everything else **LOW/paper-specific**.
4. **Duplication:** Orlicz in subdiffusive-process (`Probability/Orlicz*`, `Probability/OGammaTwo*`), CLT (`Probability/Orlicz*`), Superdiffusion (`Probability/`): pick CoarseGraining's. Section 2-8 content overlaps Superdiffusion's Sections in the same ABK model family but with different hypotheses (critical vs gamma-self-similar).

---

## 5. nitromannitol/subdiffusive-process  (84 MB, the largest)

1. **Result:** Armstrong-Bou-Rabee-Kuusi, anomalous scaling limit of a Brownian particle in a log-correlated potential (arXiv:2610.12335): scaling limit to a singular non-Gaussian diffusion (`process_convergence`), quantitative homogenization uniform in the cutoff,
   large-scale Hölder regularity. 5,896 Lean files, 84.0 MB, v4.35.0-rc2. **Files have no copyright/author header** (all sampled files start with `module`/docstring; CITATION.cff credits Armstrong, Bou-Rabee, Kuusi; LICENSE Apache-2.0).
   README: no `sorry`, standard axioms. Depends on CoarseGraining + MarkovProcess.
2. **General modules** (my sparse clone of selected dirs):
   * **`DirichletForm/` (105 files, 16,604 lines): "self-contained, reusable Dirichlet-form library"**. Docstring: imports only Mathlib, can be lifted into a standalone Lake package (I saw a few imports from `SubdiffusiveProcess.Geometry/Sobolev/VariationalResponses`, so
     not completely self-contained, **inferred as ~10 files**). Contents: `ClosedForm` on `Lp R 2 m`, Dirichlet forms (unit contraction), regular and strongly local forms, Beurling-Deny locality, killed forms (`IsKilledPart`), resolvent (`IsResolvent`), energy measure (`EnergyMeasure*`),
     truncations, weighted forms, and the Fukushima-Oshima-Takeda ("FOT") chain: capacity, core calculus, quasi-continuity (`FOTQuasiContinuous*`), energy-measure existence/uniqueness via Riesz, locality, Leibniz/chain rule. Largest file `FOTProduct.lean` 1,128 lines.
   * `Probability/` (197 files, 27k lines): Prokhorov (`ProkhorovTight/Compact/Embedding`, 320 lines), `SkorokhodRepresentation` (92 lines), Orlicz/`OGammaTwo*`, martingale powers/maximal moment, subsequences in probability, GMC field laws, `Diffusion/` (Hunt-process kernel identification: `HuntChapmanKolmogorov`, `HuntContinuity*`, `Gaussian*`, `LaplacianGenerator`, `BrownianDensity`, `VariationalResolvent`), `BrownianProduct/`.
   * `Processes/` (32 files, 6.9k lines): Feller realization from a resolvent (`FellerFromResolvent`, `FellerRealization*` over MarkovProcess), uniqueness of resolvent solutions, `E7/` (Galerkin/Markov gradient forms, part domain). 
   * `MultiplicativeChaos/` (30 files, 7k lines): Gaussian multiplicative chaos as martingale limits, Doob L^p, vague limits/Riesz, zero-one law (Stochastic; GMC for log-correlated fields, MEDIUM-LOW for MFG).
   * `Besov/` (40 files, 5.3k), `Sobolev/` (187, 22k), `Analysis/` (148, 23k), `Geometry/` (50, 5.3k), `EllipticRegularity/` (21, 5.2k), `MeyersRegularity/` (22 files, 2.9k lines: `exists_meyers_estimate`, reverse Hölder/Meyers higher integrability; uses `Homogenization`): cube-based H^1/H^1_0 carriers, traces, fractional Sobolev on cubes, harmonic cell errors, reflection/folding: mostly tied to `TriadicCube` and the paper.
   * Others: `CoarseGrainingVocab/` (2,177 files, 26.9 MB) and `Paper/` (1,798 files, 43 MB) = paper-specific.
3. **Verdicts**
   * **DirichletForm library: HIGH** (Stochastic/Elliptic/FokkerPlanck-adjacent; Mathlib has nothing; abstract L^2 setting; the ~16k lines of FOT can be taken wholesale, perhaps trimming to the Basic/Energy/Regular/Killed/Resolvent/EnergyMeasure core of ~3-5k lines first (inferred sizes)).
   * Prokhorov sequential compactness: **LOW** (Mathlib now has `Measure/Prokhorov.lean`); Skorokhod representation (92 lines): **MEDIUM** (Mathlib appears not to have it).
   * Meyers estimate: **MEDIUM-HIGH** (Elliptic) but on `Homogenization` carriers; Hunt-process/Gaussian-kernel identification: MEDIUM (overlaps MarkovProcess `Examples/`); MultiplicativeChaos: MEDIUM-LOW; rest LOW/paper-specific.
4. **Duplication:** `Processes/FellerRealization*` and `Probability/Diffusion/Hunt*` partly redo what MarkovProcess does (they extend it). Orlicz duplicates CLT/Superdiffusion/CoarseGraining. `Sobolev`/`Analysis`/`Geometry` cube material duplicates CoarseGraining and Superdiffusion.

---

## 6. scottnarmstrong/ASDExplicitGamma

1. **Result:** explicit threshold gamma <= 17/50000 for the renormalization induction in Superdiffusion for the planar q (x) q Gaussian model (`explicit_induction_bounds`, `inductionState_of_explicit`). 6,799 Lean files, **71.4 MB**, of which `Numerics/` 2,489 files / 41.5 MB, `Native/` 1,501 files; v4.35.0-rc2.
   **No copyright header** in sampled files; CITATION.cff credits Armstrong, Bou-Rabee, Kuusi; Apache-2.0. No `sorry`, 5 theorems checked to standard axioms. Depends on Superdiffusion (pinned).
2. **General modules:** none (certified numerics for one model; `Gaussian/` 288 files is the q-kernel covariance of this model).
3. **Verdict:** **LOW/paper-specific** throughout. Possibly of interest only as a demonstration of the exact-rational-arithmetic certification style (inferred).
4. **Duplication:** none; it is a client of Superdiffusion.

---

## 7. scottnarmstrong/GMCExplicitDelta

1. **Result:** explicit disorder-strength thresholds delta <= 0.36665 (d=2), 0.18870 (d=3), 0.15698 (d=4) for the coarse-graining cascade of the log-correlated model. 504 files, 2.9 MB (small), v4.35.0-rc2. **No file headers**; CITATION.cff credits Armstrong, Bou-Rabee, Kuusi. No `sorry`/axioms per README. Depends on subdiffusive-process.
2. **General modules:** none (`Haar/`, `Insertion/`, `Averaging/`, `Coarse/` are model-specific).
3. **Verdict:** **LOW/paper-specific.**
4. **Duplication:** client of subdiffusive-process.

---

## 8. nitromannitol/FPP-variance

1. **Result:** two papers of Armstrong-Bou-Rabee: sublinear variance bounds for first-passage percolation (`CurvatureVariance`: lattice FPP, curvature => variance; `IsotropicVariance`: rotationally invariant FPP in R^d on Poisson/white-noise environments). 990 files, 7.6 MB, v4.35.0-rc2.
   Header: `Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee ... Authors: Scott Armstrong, Ahmed Bou-Rabee`. README: no `sorry`, no extra axioms. Mathlib only.
2. **General modules (copied in both libraries, `*/Infra/`, ~1 MB each):**
   * `EfronStein/` (Finite, FiniteExtended, Countable, Conditional, Coordinates, AllLabels, PartialIntegral; ~140 KB): `efronStein_fin` (`Var F <= (1/2) sum_i E int (F x - F(x with x_i replaced by y))^2`) on finite products, and the countable-product version under `Measure.infinitePi`; only `MemLp F 2` is assumed.
   * `Entropy/` (Basic, Tensorization, Martingale, Splice, ModifiedPoincare, ~110 KB): entropy tensorization on `infinitePi` (`Ent <= sum E Ent_i`), Benaim-Rossignol modified Poincare inequality (`Var f log(Var f/ sum ||Delta_i f||_1^2) <= sum E (R_i f)^2`).
   * `Concentration/` (Herbst, BoundedDifference, Theorem7 = Boucheron-Lugosi-Massart Thm 7, Tails, Truncation, UnitDifferenceVersion; ~60 KB): Herbst argument (`mgf_sub_integral_le_of_eentropy_le`), sub-Gaussian tails, bounded-difference concentration.
   * `Instances/Poisson*` (~100 KB): Poisson point-process environments as product-space data (`PoissonConfigurations`, `PoissonRealization`, `PoissonLocality`) used for the entropy method; `Arrays/`, `Curves/` (rectifiable curves, reparametrization, arc-length), `Measurability/` (measurability of minimizers/passage times via analytic sets): FPP-specific but tool-like.
   * `FPP/` (CurvatureVariance only): time constant, Kesten bounds, geodesics: paper-specific.
3. **Verdicts:** Efron-Stein + entropy tensorization + Herbst/bounded-difference concentration: **HIGH** (Stochastic/Transport concentration of measure; Mathlib has none; general and Mathlib-only; ~45 files, ~300 KB). Poisson-environment layer: MEDIUM. Rest LOW.
4. **Duplication:** Efron-Stein/Entropy/Concentration infrastructure is copied verbatim-ish into `IsotropicVariance/Infra` and `CurvatureVariance/Infra` (file names and sizes nearly identical, e.g. `EfronStein/Finite` 21k both): pick `IsotropicVariance/Infra` (has `Concentration/` and `Example/` too). elboim-sly has its own Freedman's inequality (martingale concentration) – different tool.

---

## 9. scottnarmstrong/Critical2DKPZ

1. **Result:** Berger-Caravenna-Clark-Dunlap-Gu-Liu-Nakajima-Sun-Tsai-Xie-Zygouras, the critical 2D KPZ process (arXiv:2610.31614): convergence of polymer partition functions to the critical 2D SHF, Gaussianity at small scales, Ehrhard-type law, scaling covariance. 2,310 files, 20.9 MB, v4.35.0-rc2. Header: `Copyright (c) 2026 Scott Armstrong ... Authors: Scott Armstrong`. README: standard axioms only; a script audits 26 theorems. Mathlib only. Some files credit "Adapted from A. Bou-Rabee's Lattice-Probability development (Apache-2.0)" (e.g. `Analysis/Sobolev/Rellich/Basic.lean`).
2. **General modules:**
   * `Spectral/` (14 files, ~210 KB): **Bochner-Schwartz representation** (positive-definite locally L^2 kernels => spectral measure), Riesz, Schwartz extension, `RadialBessel`, Fourier conventions.
   * `Ehrhard/` (80 files, 426 KB): Ehrhard's Gaussian inequality for convex sets (`GaussianSetInequality`), Ornstein-Uhlenbeck semigroup (`OUFamily`, `OUGenerator`, `OUCommutation`, `OUTimeDependent`...), Gaussian heat/bridge derivatives (`GaussianHeat`, `GaussianBridgeDerivative`), Gaussian CDF, quantile clipping.
   * `Analysis/` (91 files, 660 KB): `Sobolev/` (local negative Sobolev spaces `LocNegSobolev*` with Rellich compactness, Plancherel, Fourier readout, finite-dim cylinder approximation: `FiniteDimTightConvergence` = "tight laws converge weakly when finite-dim laws converge and cylinder maps generate Borel"), `Heat/` (heat semigroup, moments), Laplace transform uniqueness (`LaplaceUniqueness`, `DoubleLaplaceUniqueness*`), `Lattice/` (lattice sampling, volumes).
   * `RandomWalk/Port/Walk/` (~25 files, ~230 KB; credited as a port): simple random walk Green function bounds, **local CLT** (`LocalCLT`, `PairedLocalCLT`), Fourier representation, Gaussian bridge.
   * `Renewal/` (35 files, 210 KB): renewal theory (local limit, critical window, Laplace/tilting).
   * `SHF/` (926 files), `Extensions`, `MomentBounds`, `Smoothing`, `LocalSobolev`, `Collision`, `Polymer`: paper-specific.
3. **Verdicts:** Bochner-Schwartz: **HIGH-MEDIUM** (Fourier analysis; Mathlib has Schwartz/Fourier inversion but not this); OU semigroup + Ehrhard + Gaussian heat smoothing: **MEDIUM-HIGH** (Stochastic/Gaussian measures; OU is also a standard Fokker-Planck example);
   random-walk local CLT and Green functions: **MEDIUM** (Z^d only); local negative Sobolev + Rellich: MEDIUM; Laplace uniqueness: MEDIUM (small); renewal theory: LOW-MEDIUM; SHF/polymer: LOW.
4. **Duplication:** Gaussian/heat/OU pieces overlap RegularityStructures (`Analysis/Heat`, `Probability/Gaussian*`); Fourier/Plancherel on R^d might duplicate Mathlib. `RandomWalk` is also partly in elboim-sly `SRW/`.

---

## 10. scottnarmstrong/DOZZ

1. **Result:** Kupiainen-Rhodes-Vargas theorem: probabilistic Liouville three-point structure constants = DOZZ formula, plus reflection coefficient. 2,225 files, 16.8 MB, v4.35.0-rc2. Header: `Copyright (c) 2026 Scott Armstrong and Amelie Loher` (no `Authors:` line seen). README: no `sorry`, standard axioms. Mathlib only.
2. **General modules:**
   * `DOZZ/Brownian/` (195 files, 2.8 MB): Brownian exponential martingale, optional stopping (`brownian_exponential_countable_range_optional_stopping`), **running maximum, first passage / barrier hitting densities with drift** (`Barrier/FirstHitDensity`, `FirstPassage`, `PositiveDrift`, `ZeroDrift`), killed Brownian Markov kernel (`KilledMarkov`: weak Chapman-Kolmogorov for killed endpoint law), restart at stopping times (`Barrier/Restart`), Brownian motion conditioned to stay negative/entrance laws (`Conditioned*`), couplings (`Coupling/`), Gaussian tilting. Built on Mathlib's `IsPreBrownianReal` and path space `BrownianPath`.
   * `GaussianFields/WhiteNoise/` (10 files, 229 KB: `Isonormal` 48 KB, `GaussianSequence`, Haar basis completeness `HaarBasis/Completeness` – "port of the corresponding GaussianFields source module"); `GaussianFields/LogCorrelated/ABK` (26 files, 328 KB: ABK log-correlated field construction).
   * `DOZZ/GFF`, `GFFStructure` (73 files): Gaussian free field on the circle/disk/torus/sphere, Poisson kernel and formula, Kolmogorov-Chentsov countable-family estimates ("adapted from the Brownian-motion formalization of Remy Degenne and collaborators", `GFFStructure/KolmogorovInequality`), metric chaining, Hölder versions.
   * `DOZZ/GMC` (368 files, 4 MB): Gaussian multiplicative chaos on the circle with uniqueness; `Hypergeom`, `Upsilon`, `FourPoint`, `ShiftEquations`: paper-specific.
3. **Verdicts:** Brownian barrier/first-passage/killed-path blocks: **MEDIUM-HIGH** (Stochastic; exit times of BM through levels; reflection principle-type laws; relevant to optimal stopping/HJB exit problems); Brownian exponential martingale + optional stopping: **MEDIUM** (short, easy);
   Isonormal + Haar basis completeness: **MEDIUM** (duplicate of RegularityStructures `Isonormal` and elboim-sly `Brownian/LevyCiesielski`); GFF/GMC: **LOW-MEDIUM**; Hypergeometric/Upsilon: LOW.
4. **Duplication:** Brownian existence & Markov property overlap with MarkovProcess (`Examples/BrownianMotion`, `Trajectory/`) and elboim-sly; Kolmogorov-Chentsov overlaps MarkovProcess/RegularityStructures; isonormal overlaps RegularityStructures.

---

## 11. scottnarmstrong/Frohlich-Spencer

1. **Result:** Frohlich-Spencer theorems (1981 Kosterlitz-Thouless; 1982 massless phases of U(1) lattice gauge theory/long-range order in XY; 1983 Anderson localization). 1,668 files, 17.2 MB, v4.35.0-rc2. Header: `Copyright (c) 2026 Scott Armstrong, Amelie Loher ... Authors: Scott Armstrong, Amelie Loher`. README: results stated in one-line "anchor" files; standard axioms. Mathlib only.
2. **General modules (`FroehlichSpencer/Infra/`, 58 files, 510 KB):**
   * `Ergodic/` (Maximal, MaximalDiscrete, Pointwise, Density, LocalErgodic, Variance): **Wiener maximal inequality and pointwise ergodic theorem for cube averages on Z^nu** (`ae_tendsto_cubeAverage`, product measures). Mathlib has no Birkhoff theorem (grep).
   * `Spectral/` (Courant-Fischer min-max, Weyl inequality, Cauchy interlacing, continuity of sorted eigenvalues, spectral counting, resolvent norm; ~110 KB). `Stieltjes/` (Stieltjes transform, Poisson inversion, uniqueness `Inversion`, eigenvalue measure; ~85 KB). `Resolvent/Decoupling`. `Green/CombesThomas` (finite-volume Combes-Thomas). `Wegner/` (Wegner estimate). `Combinatorics/Animals`, `Lattice/`, `ProductMeasure`.
   * `BKT/`, `FS82/`, `T12`, `IDS`...: Villain/Coulomb gas/SOS/rotator models: paper-specific.
3. **Verdicts:** Pointwise ergodic theorem on Z^nu: **MEDIUM** (probability foundations; discrete groups only); Hermitian matrix spectral (Courant-Fischer/Weyl/interlacing): **MEDIUM** (Mathlib gap; finite-dim only); Stieltjes inversion: LOW-MEDIUM; rest **LOW/paper-specific**.
4. **Duplication:** Ergodic/zero-one overlap with elboim-sly `Ergodic/` (mixing => zero-one for translations). Hermitian spectral tools duplicated nowhere else.

---

## 12. scottnarmstrong/balaban-lean

1. **Result:** Balaban's low-temperature renormalization group for O(N) spin models - **unfinished**: the two main theorems are stated and frozen but unproved (2 registered `sorry` placeholders); about 1.09 million lines written (README). 3,715 Lean files, **62.5 MB**, v4.35.0-rc2. Header (in sampled files): `Copyright (c) 2026 Scott Armstrong ... Authors: Scott Armstrong`; root file has none. Mathlib only.
2. **General modules:** small: `Analysis/` (16 files, 150 KB: analytic parameter integrals, Schwarz lemma balls, matrix resolvent/determinant-exp limits, infinite products), `Green/` (171 files: block Poincare, coercivity, Combes-Thomas for lattice operators, `CauchyInverse`), `Gaussian/`, `Background/`, `Lattice/`.
3. **Verdict:** **LOW/paper-specific**, and the repo is incomplete, so no theorem to rely on. (`Analysis/ParamIntegralAnalytic`, `ParamIntegralDominated`: analytic dependence of parametric integrals, **LOW-MEDIUM**, but check Mathlib first.)
4. **Duplication:** Combes-Thomas also in Frohlich-Spencer.

---

## 13. scottnarmstrong/elboim-sly

1. **Result:** Elboim-Sly, infinite cycles in the interchange process on Z^d, d >= 5 (arXiv:2211.17023), with the Zaitsev/KMT coupling replaced by two proved couplings. 1,327 files, 8.4 MB, **~180,000 lines**, Lean **v4.35.0**. Header: `Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee ... Authors: Scott Armstrong, Ahmed Bou-Rabee`. README: no `sorry`, standard axioms, nothing cited is assumed. Mathlib only.
2. **General modules (`ElboimSly/Foundations/`, 641 files, 4.3 MB):**
   * `Brownian/` (60 files, 560 KB): **existence of standard d-dimensional BM from scratch by Levy-Ciesielski** (`exists_standardBrownianMotion`, `isStandardBrownianMotion_levyCiesielski`, Schauder functions, Gaussian-series), Gaussian characterization (`isStandardBrownianMotion_of_gaussian`), Markov/invariance/reflection, occupation times, hitting/escape estimates, self-intersection.
   * `StrongApprox/` (73 files, 566 KB): strong Markov property for real BM (`isStandardRealBM_procShift`, `indep_stopped_procShift`), **KMT-type dyadic coupling for Poisson/binomial increments** (`poisson_kmt_coupling`, `Tusnady*`), Chernoff, Wald, Stirling, Gaussian quantile, `x1theta_coupling` (strong approximation of sums of bounded sign-symmetric vectors).
   * `PPP/` (74 files, 452 KB): **Poisson point processes**: existence (`isPoissonPointProcess_exProc`), Mecke / factorial moment measures (`lintegral_meckePhi`), dissecting systems, independence, exploration schemes.
   * `Concentration/` (17 files, 116 KB): **Freedman's inequality** (maximal form, supermartingale), Bernoulli/Binomial/geometric domination and tails.
   * `Ergodic/` (4 files): zero-one law by mixing for translation-invariant events; `SRW/` (112 files, 614 KB): continuous-time random walk estimates; `Cyclic/` (268 files), `Interchange/`: paper-specific.
3. **Verdicts:** BM existence + strong Markov for BM: **HIGH** (Stochastic) – an independent, Mathlib-only existence proof (Mathlib has only `IsBrownianReal` definitions); Poisson point processes (existence, Mecke): **HIGH** (Stochastic/Transport; Mathlib has only the Poisson distribution); Freedman + Chernoff/binomial tails: **MEDIUM-HIGH**;
   KMT/Tusnady coupling: **MEDIUM** (propagation of chaos / mean-field limit couplings); SRW estimates: MEDIUM-LOW; interchange process: LOW.
4. **Duplication:** BM existence also in MarkovProcess (via Kolmogorov-Chentsov + heat semigroup) – two independent routes; strong Markov for BM also follows from MarkovProcess's general strong Markov. Freedman vs. FPP-variance Efron-Stein: different tools, no overlap.

---

## 14. scottnarmstrong/BKARForestFormula

1. **Result:** Brydges-Kennedy-Abdesselam-Rivasseau forest interpolation formula (cluster-expansion tool). 59 files, 0.75 MB, Lean **v4.33.0**. **No copyright/author headers**; CITATION.cff credits Armstrong; Apache-2.0. No `sorry` in library (1 intentional in Audit challenge), no custom axiom.
2. **General modules:** `BKAR/` (forests, tree-graphs, simplex sector partition, `Formula`, `Interpolation`, `Differential`), ~0.75 MB total.
3. **Verdict:** **LOW** for MFG (combinatorial interpolation for statistical-mechanics cluster expansions); useful only if lattice cluster expansions appear. Self-contained and clean (59 files).
4. **Duplication:** none.

---

## 15. Cross-repo duplications (pick one version)

| Block | Where it occurs | Recommended source |
|---|---|---|
| Kolmogorov-Chentsov modification / Hölder paths | MarkovProcess `Continuity/` (Feller, general metric state space, quantitative modulus + tightness, ~3.2k lines); RegularityStructures `Probability/KolmogorovChentsov*` (unit interval, complete metric space, ~2k lines, simplest statement `exists_kolmogorov_chentsov_modification`); DOZZ `GFFStructure/KolmogorovInequality` (adapted from Degenne et al.) | MarkovProcess for the process/path-space version; RegularityStructures' theorem as the clean stand-alone statement |
| Brownian motion existence | MarkovProcess `Examples/BrownianMotion*` (via heat semigroup + KC); elboim-sly `Brownian/` (Levy-Ciesielski, independent of KC); DOZZ `Brownian/` (uses Mathlib's `IsPreBrownianReal` + Wiener path space) | MarkovProcess (also gives Markov/strong Markov); keep elboim-sly's Levy-Ciesielski only if a constructive proof is wanted |
| Isonormal Gaussian / white noise | RegularityStructures `Probability/Isonormal`, `WhiteNoise*`; DOZZ `GaussianFields/WhiteNoise/Isonormal` + Haar; elboim-sly `Brownian/GaussianSeries` | RegularityStructures (with Poincare/Stein/Malliavin) |
| Efron-Stein / entropy / Herbst | FPP-variance `IsotropicVariance/Infra` and `CurvatureVariance/Infra` (two near-identical copies) | `IsotropicVariance/Infra` |
| Orlicz O_Psi tails | Superdiffusion, SuperdiffusionCLT, subdiffusive-process (each its own), upstream CoarseGraining `IndependentSums` | CoarseGraining's (not in my list); else subdiffusive-process |
| Divergence-form / De Giorgi / Campanato / Schauder-by-freezing | Superdiffusion `StochasticProcess/Common`; subdiffusive-process `Sobolev`/`EllipticRegularity`/`MeyersRegularity`; SuperdiffusionCLT `Sobolev`; upstream CoarseGraining `Homogenization` | Superdiffusion `StochasticProcess/Common` (general coefficient field) |
| Feller process from a resolvent/weak solution | MarkovProcess `Semigroup/Generation`; subdiffusive-process `Processes/FellerFromResolvent`; Superdiffusion `Section5/Field/WholeSpace*` | MarkovProcess for abstract; Superdiffusion for the divergence-form instance |
| Heat kernel/heat semigroup | RegularityStructures `Torus/` + `Analysis/Heat` (T^3), Critical2DKPZ `Analysis/Heat`, MarkovProcess `Examples/HeatSemigroup*` (R, Euclidean), subdiffusive-process `Probability/Diffusion/Gaussian*` | MarkovProcess (R^d); RegularityStructures for T^d (needs de-hardwiring d=3) |
| Zero-one law / mixing for translation | elboim-sly `Ergodic/`, Frohlich-Spencer `Infra/Ergodic` | elboim-sly (shorter), Frohlich-Spencer for pointwise theorem |
| Combes-Thomas | Frohlich-Spencer `Green/CombesThomas`, balaban-lean `Green/CombesThomas` | Frohlich-Spencer (self-contained) |
| Gaussian heat/OU semigroup | Critical2DKPZ `Ehrhard/`, RegularityStructures `Analysis/Kernel/Gaussian` | Critical2DKPZ (OU generator + commutation) |
| Client repos of upstream | ASDExplicitGamma -> Superdiffusion; GMCExplicitDelta -> subdiffusive-process | take nothing from the clients |

## 16. Ranked table of blocks for Lean4MFG

Value = relevance for MFG analysis/PDE/stochastic foundations; Cost = size/dependence (S < 3k lines, M 3-15k, L > 15k; inferred where marked).

| Rank | Block | Repo / path | Chapter | Mathlib / ours overlap | Verdict | Cost |
|---|---|---|---|---|---|---|
| 1 | Continuous-path Feller/Markov process, uniqueness, strong Markov, Dynkin, exit laws, Feynman-Kac, killed processes | MarkovProcess `MarkovProcess/{Kernel,FiniteTime,DenseTime,Trajectory,Path,Restart,Feller,Killed,Lifetime}` (~40k lines) | Stochastic (FokkerPlanck, Elliptic by probabilistic representation) | Mathlib: Ionescu-Tulcea only; ours: none | HIGH | L |
| 2 | C0-semigroup theory: generator, resolvent, Hille-Yosida generation, Trotter-Kato, Duhamel | MarkovProcess `Semigroup/` (3.9k) | FunctionalAnalysis / Parabolic | none in Mathlib, none in ours | HIGH | S-M, Mathlib-only |
| 3 | Kolmogorov-Chentsov, path modulus, tightness on C([0,inf),X) | MarkovProcess `Continuity/`, `Path/` (~4k); RegularityStructures `Probability/KolmogorovChentsov*` (2k) | Stochastic | Mathlib: definition only | HIGH | S-M |
| 4 | Heat semigroup => Brownian motion (law, generator = Laplacian/2) | MarkovProcess `Examples/` (3k) | Stochastic / Parabolic | Mathlib: `IsBrownianReal` definition | HIGH | S (needs 1,3) |
| 5 | Dirichlet-form library (closed forms, regular/local, killed, resolvent, energy measures, FOT capacity/quasi-continuity) | subdiffusive-process `SubdiffusiveProcess/DirichletForm` (16.6k lines, 105 files) | Stochastic / Elliptic | none | HIGH | M-L (core ~3-5k inferred) |
| 6 | Efron-Stein, entropy tensorization, modified Poincare, Herbst, bounded-difference concentration | FPP-variance `IsotropicVariance/Infra/{EfronStein,Entropy,Concentration}` (~300 KB) | Stochastic / Transport (concentration, propagation of chaos) | none in Mathlib | HIGH | M |
| 7 | BM from scratch (Levy-Ciesielski), strong Markov for BM, Poisson point processes (existence, Mecke), Freedman, KMT/Tusnady coupling | elboim-sly `Foundations/{Brownian,StrongApprox,PPP,Concentration}` | Stochastic | none in Mathlib (PPP, Freedman, KMT) | HIGH (BM/PPP), MEDIUM (KMT) | M-L each |
| 8 | Gaussian Poincare/Stein/Isserlis, isonormal & white noise, cylindrical Malliavin calculus, L^p spectral gap | RegularityStructures `Probability/{Gaussian*,Isonormal,WhiteNoise*,Malliavin*,LpSpectral*}` (~11k lines) | Stochastic | none in Mathlib | HIGH (Poincare/Stein/isonormal), MEDIUM (Malliavin) | M |
| 9 | Divergence-form operators with bounded measurable coefficients: weak solutions -> resolvent -> semigroup, De Giorgi, Campanato-Hölder, freezing-Schauder | Superdiffusion `Algsuperdiff/StochasticProcess/Common` (48.8k lines; depends on CoarseGraining `Homogenization`) | Elliptic / Parabolic / FokkerPlanck | ours has torus/box/cylinder Sobolev only; none for De Giorgi | HIGH value, high cost | L (+ CoarseGraining) |
| 10 | Brownian barrier hitting densities with drift, killed endpoint kernels, exponential martingale, conditioned BM | DOZZ `DOZZ/Brownian/{Barrier,Conditioned*,Foundations}` (~1.5 MB) | Stochastic / HamiltonJacobi (exit problems) | partial (Mathlib martingales) | MEDIUM-HIGH | M-L |
| 11 | Mild solutions of semilinear heat equations (Picard in weighted norm), parabolic maximum principle, heat kernel and Hölder-Besov norm on T^3 | RegularityStructures `PDE/`, `Torus/` (12k lines, d = 3 fixed) | Parabolic / Holder | ours: torus Fourier/Sobolev | MEDIUM-HIGH, needs generalisation to T^d | M |
| 12 | Bochner-Schwartz, OU semigroup + Ehrhard inequality, random-walk local CLT, Laplace uniqueness, local negative Sobolev + Rellich | Critical2DKPZ `Spectral/`, `Ehrhard/`, `RandomWalk/Port`, `Analysis/` | Lp/Fourier, Stochastic, Sobolev | partly Mathlib Fourier; Ehrhard none | MEDIUM | M each |
| 13 | Meyers higher integrability, divergence W^{2,p}, K-method interpolation | subdiffusive-process `MeyersRegularity` (2.9k), SuperdiffusionCLT `Sobolev` (127 KB) | Elliptic / Sobolev | none | MEDIUM (CoarseGraining-dependent) | S-M |
| 14 | Pointwise ergodic theorem for Z^nu (Wiener maximal), Hermitian spectral tools (Courant-Fischer, Weyl, interlacing), Stieltjes inversion | Frohlich-Spencer `Infra/{Ergodic,Spectral,Stieltjes}` | Stochastic foundations / LinearAlgebra | none | MEDIUM | S-M |
| 15 | Skorokhod representation, Orlicz tail calculus, martingale maximal moments | subdiffusive-process `Probability/`, SuperdiffusionCLT `Probability/Orlicz*` | Transport / Stochastic | Prokhorov already in Mathlib | MEDIUM-LOW | S |
| 16 | Q-distributions / regularising-semigroup abstraction | RegularityStructures `Analysis/Semigroup` | Holder (negative regularity) | none | MEDIUM-LOW | S-M |
| 17 | Gaussian multiplicative chaos, GFF | DOZZ `GMC`, `GFF*`; subdiffusive-process `MultiplicativeChaos` | Stochastic | none | LOW-MEDIUM | L |
| 18 | BKAR forest formula | BKARForestFormula | - | none | LOW | S |
| 19 | Regularity structures, Phi^4_3, SHF, Balaban RG, Fröhlich-Spencer models, ASD/GMC explicit constants | RegularityStructures, Critical2DKPZ, balaban-lean (incomplete), Frohlich-Spencer, ASDExplicitGamma, GMCExplicitDelta | - | - | LOW/paper-specific | - |

## 17. Practical notes for porting

* Highest return per line: ranks 2-4 (MarkovProcess semigroups, Kolmogorov-Chentsov, BM) and rank 6 (Efron-Stein/concentration); both Mathlib-only and self-contained.
* Attribution: keep `Authors: Scott Armstrong` (and co-authors where the file says so); files in subdiffusive-process, GMCExplicitDelta, ASDExplicitGamma and BKARForestFormula carry no header, so credit comes from CITATION.cff / README (Armstrong, Bou-Rabee, Kuusi; BKAR: Armstrong plus the formula's authors). Some files say "adapted from" Degenne et al. `brownian-motion` (DOZZ) and A. Bou-Rabee's Lattice-Probability (Critical2DKPZ): preserve those notes.
* All files are Lean `module` files with `public import`; our conventions require `import Mathlib`, a namespace matching path, and no `import Lean`/metaprogramming; run `mfg.py check` on any ported file.
* CoarseGraining (module `Homogenization`) is a de facto fifth upstream for items 9 and 13; it was not in the requested list but is where the cube/Sobolev vocabulary actually lives. A separate survey of it is needed before committing to items 9 and 13.
* None of the repos' READMEs/comments contained instructions directed at an agent.

## 15b. Duplications resolved by the "most general version prevails" rule

Compared from statements I read (hypotheses H, conclusion C). "(inferred)" = not read in full. Applies on top of the 15 table, which names a recommended source by size/cleanliness; where they differ, 15b governs.

1. **Kolmogorov-Chentsov.**
   * Mathlib `Probability/Process/Kolmogorov.lean`: only `IsKolmogorovProcess X P p q M` (index `T` any (e)metric space, real `p,q>0`, pairs measurable, `∫⁻ edist(X s,X t)^p ≤ M edist s t^q`); no theorem.
   * DOZZ `GFFStructure/KolmogorovInequality` (adapted from Degenne et al.): estimates built on `IsAEKolmogorovProcess`, index set `U` of finite diameter with covering exponent `d`, real `p>0`, `d<q`, `β<(q-d)/p`, countable families, sup of `edist^p/edist^(βp)`: i.e. arbitrary `d`-dimensional index space, real p, target any (e)metric space (inferred). Quantitative bound `constL < ∞`.
   * RegularityStructures `exists_kolmogorov_chentsov_modification`: index fixed to the unit interval (d = 1), `p : ℕ`, `p·r < q-1`, target `EMetricSpace`+`CompleteSpace`+`T3Space`; conclusion: modification with a.s. `HolderWith (explicit const) r`. Stronger conclusion (explicit constant) but narrower hypotheses (d=1, integer p).
   * MarkovProcess `Continuity/`: index `ℝ≥0`, real `p>0,q>1`, but hypothesis is the Markov form `∫ dist^p P_h(y,dz) ≤ M h^q` uniform in `y`; conclusion: continuous modification, path modulus `exists_measure_compl_modulusSet_le`, tightness. Strictly weaker setting (Markov increments only).
   * **Prevails:** the DOZZ/Degenne `d`-dimensional-index, real-`p` version as the base theorem (weakest hypotheses: any index space with covering exponent d, any real p); take RegularityStructures' explicit-Hölder-constant conclusion as the target form and generalise its proof to d and real p (the Degenne estimates supply this). The Mathlib `IsKolmogorovProcess` vocabulary should be used. MarkovProcess's path-space modulus/tightness is kept only as a corollary for Markov processes. Whether the DOZZ files assemble a full modification theorem (`GFFStructure/{DenseHolder,HolderVersions,ModificationLimits}`) is **inferred**; check before committing.
2. **Brownian motion existence.**
   * Mathlib: `IsPreBrownianReal`/`IsBrownianReal` definitions, Gaussian characterisation, weak Markov; no existence.
   * elboim-sly `exists_standardBrownianMotion`: standard `d`-dim BM (`Fin d`), on a probability space carrying iid Gaussians (Levy-Ciesielski, constructive); H: given iid standard normals; C: continuous paths, covariance `δ_ij min(s,t)`.
   * MarkovProcess `Examples/BrownianMotion{,Euclidean}`: kernel `brownianMotion(E)` from **every starting point** `x` to `C(ℝ≥0,E)`, `E` a finite-dimensional inner product space, with uniqueness of the kernel and Markov property; C stronger (kernel, all starts, unique, Markov, Feller) but relies on KC + semigroup machinery.
   * **Prevails:** MarkovProcess (more general state space, starting points and conclusions). elboim-sly's route only supplies a probability-space existence statement, subsumed.
3. **Strong Markov property.** elboim-sly `isStandardRealBM_procShift`: real BM only, `τ<∞` a.s. stopping time of the natural filtration, shifted path is BM and independent of `stoppedSigma`. MarkovProcess `continuousPathTrajectory_restrict_map_shift_stoppingTime` and `..._condExp_shift_stoppingTime`: any conservative Feller semigroup on a locally compact Polish space, finite stopping time (and `StoppingLtTop`: possibly infinite, restricted to `{τ<∞}`), event-restricted restart and conditional expectations. **Prevails:** MarkovProcess (also covers `τ=∞`). Keep elboim's independence-from-stopped-σ-algebra corollary only if our Mathlib-form BM needs it.
4. **Efron-Stein.** `efronStein_fin` is identical in both FPP-variance copies (arbitrary measurable types `X i`, probability `μ i`, `F` measurable and `MemLp F 2`). Countable product: IsotropicVariance has `evariance_le_half_tsum_resampleEnergy` with only `MemLp F 2` (no measurability, uses extended variance, `Countable I`) and `..._of_measurable`; CurvatureVariance has the same lemmas under `Measurable F` and an extra `CountableProduct` file (not fully compared, inferred equivalent). **Prevails:** IsotropicVariance/Infra (a.e.-measurable `F`, extended variance). Entropy tensorization there is already in the weakest form (extended entropy `eentropy`, no integrability of `g log g`); Herbst file notes needed hypotheses `0 ≤ A` and integrable exponential moments (necessary; keep).
5. **Isonormal Gaussian / white noise.** RegularityStructures `Probability/Isonormal` and DOZZ `GaussianFields/WhiteNoise/Isonormal` have the same declarations (`gaussianL2Isometry`, `gaussianIndexTruncation`, ...; DOZZ is a "port"). RS: `ι` encodable, `ℓ²(ι)` into `L²` of the Gaussian sequence measure, charFun and law `N(0,‖c‖²)`, with `countable_of_orthonormal_of_separable`, i.e. any separable real Hilbert space; plus WhiteNoise existence and Poincare/Malliavin on top. **Prevails:** RegularityStructures (no weaker DOZZ variant seen).
6. **Zero-one law / ergodic statements.** elboim-sly `ringLaw_eq_zero_or_one`: for the specific `RingSpace d β` law and strictly shift-invariant events. Frohlich-Spencer `measure_eq_zero_or_one_of_invariant`: any probability `μ` on ℝ, product measure on `(Fin ν → ℤ) → ℝ`, events invariant a.e. under every shift, and `Ergodic (latticeShift ...)`; plus Wiener maximal and pointwise ergodic theorem. **Prevails:** Frohlich-Spencer (a.e. invariance, arbitrary base law; note the base space is ℝ only, a generalisation to a standard Borel base would be weaker-hypothesis still, inferred). Mathlib has Kolmogorov 0-1 (tail events) and `Ergodic` basics but no lattice-shift ergodicity.
7. **Heat kernel / heat semigroup.** MarkovProcess: semigroup of Gaussian kernels on ℝ and on any finite-dim real inner product space, generator `1/2 Δ` for `C²` with `f,f''` vanishing at infinity (uniform convergence of difference quotients). RegularityStructures: periodised kernel on `T³` only, with kernel bounds and Hölder-Besov norm; Critical2DKPZ: ℝ^d `Analysis/Heat`. **Prevails:** MarkovProcess on ℝ^d (any dimension); for the torus, RegularityStructures' T³ results must be generalised to T^d (hard-wired `Fin 3`), they are not a drop-in.
8. **Divergence-form/De Giorgi/Campanato chain.** Superdiffusion `StochasticProcess/Common`: bounded measurable uniformly elliptic `a = νI+k` with `k ∈ W^{1,∞}` antisymmetric, on cubes and R^d, Dirichlet problem, resolvent->semigroup, De Giorgi, Campanato-Hölder; subdiffusive-process `MeyersRegularity`/`Sobolev` treat symmetric-coefficient cube problems with paper-specific carriers. **Prevails:** Superdiffusion (non-symmetric coefficients include the symmetric case; stated for a general field, any `d` with a 2-D special case). The Meyers estimate (subdiffusive-process) is a separate theorem, not duplicated.
9. **Orlicz O_Γ tail calculus.** SuperdiffusionCLT's triangle inequality for `σ ≥ 1` **assumes** a named external hypothesis (docstring: prefactor-one sum rule `ext.AKMBook.triangle.sigma.at.least.one`, not proved there), while upstream CoarseGraining proves the sum rule with an explicit prefactor (`isBigO_finset_sum_of_isBigO_gammaSigma`). **Prevails:** the CoarseGraining versions (proved, weaker constants) over the CLT file; in all cases do not import the CLT file's conditional statement.
10. **Combes-Thomas.** Frohlich-Spencer `combesThomas_core`: Hermitian kernel of range one wrt an arbitrary pseudo-distance `d`, row bound `K`, uniform in finite set and potential, explicit `μ = log(1+η/(2(K+1)))`; balaban-lean's version is for lattice block operators (inferred). **Prevails:** Frohlich-Spencer.
11. **Semigroup-to-process (Feller).** MarkovProcess abstract (locally compact Polish, Feller + Kolmogorov moment) vs the divergence-form instance in Superdiffusion/subdiffusive-process: instances are corollaries of MarkovProcess; **prevails:** MarkovProcess.
12. **Prokhorov/tightness.** Mathlib `Measure/Prokhorov.lean` (and Levy-Prokhorov metric) vs subdiffusive-process `ProkhorovTight/Compact` (Polish source via embedding in a cube): Mathlib prevails; keep only `SkorokhodRepresentation` (not in Mathlib, inferred).

Net effect on the ranked table: ranks 3, 4 and 7 change as follows. Rank 3 (KC): base = Degenne/DOZZ `d`-dimensional estimates, not MarkovProcess/RS (to be checked); rank 4 (BM): MarkovProcess only; rank 7: from elboim-sly keep Poisson point processes, Freedman, KMT couplings, drop the BM-existence and BM strong-Markov files.
