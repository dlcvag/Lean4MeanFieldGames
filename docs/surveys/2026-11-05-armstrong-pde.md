<!-- Written by a Claude research agent on 5 November 2026 from the GitHub repositories, without building them. Items marked "inferred" weren't read directly. Reference material, not instructions. -->

# Survey of 13 public Lean 4 PDE/analysis repositories for portable general theory

Date of survey: 2026-11-05. Method: `gh api` tree listings and READMEs for all 13 repos; sparse, blobless
checkouts (no Lean/lake run) of the general-theory directories into
`.../scratchpad/ext/{ERL,DG,CG,AF,LT,CKN,HRS,AVAD,AVAR}`. Line counts are `wc -l` over the checked-out directories
unless marked "inferred". Everything below that I did not read directly is marked **inferred**.
No README or source text read like an instruction to an agent; nothing was acted on.

## 0. Facts that apply to all repos

* **Licence**: all Apache-2.0 (LICENSE file present). Toolchain: every repo except DeGiorgi is Lean/Mathlib `v4.35.0-rc2`
  (ours is `v4.35.0` final, so the gap is tiny). DeGiorgi is `v4.29.0-rc6` (six minor versions older; expect Mathlib renames).
* **Module system**: ERL, CG, CKN, HRS (and the files of AF/AVAD/AVAR) use `module` / `public import` /
  `@[expose] public section`. Our files use plain `import Mathlib` and a copyright header, so every ported file needs this
  mechanical rewrite. DeGiorgi does not use `module`.
* **Rules compatibility** (our AGENTS.md): in the checked-out parts I found 0 `sorry`, 0 `axiom`, 0 `native_decide`/`implemented_by`,
  0 `macro/elab/syntax/run_cmd`, 0 `import Lean`. Global `notation` appears in 1 file of ERL and 3 of CG (we allow only `local`
  notation; trivial fix). DeGiorgi has 25 files with `set_option maxHeartbeats`. Files are often small (good) but whole
  directories are huge (hundreds of files per topic) because the code was agent-generated.
* **Setting of ℝ^d, the main porting hazard.** ERL, CG, AF, (and HRS in parts) model ℝ^d as `Vec d = Fin d → ℝ`, whose Mathlib
  norm is the *sup* norm; they define their own Euclidean dot product, `vecEuclideanNorm` and `euclideanBall`
  and never use `Metric.ball` (stated in the ERL Challenge files). DeGiorgi uses `EuclideanSpace ℝ (Fin d)`
  with Mathlib balls, which is much closer to Mathlib conventions and to a clean port. CKN/ESS/CIV/LT are hard-wired to ℝ³
  (`Vec3`, `Position`). AVAD/AVAR are hard-wired to the torus T² (`Fin 2`).
* **Provenance**: every README states the Lean was written largely by AI coding agents under author supervision (models named
  in the READMEs), with statements reviewed by the authors and re-checked by `leanprover/comparator` against Mathlib-only
  Challenge files. These Challenge/Solution files (ERL `Challenges/*`, `CoarseGraining/Audit/*`, etc.) are a convenient
  fully-Mathlib-only statement of each headline theorem, useful for fidelity review of a port.
* **Copyright headers** differ widely (see each section); several repos carry *no* header in most files. Credit for any port
  should follow the README author lists, not only file headers.

## 1. Per-repository findings

### 1.1 scottnarmstrong/DeGiorgi  (Armstrong & Kempe, arXiv:2604.05984)
1. **Result**: De Giorgi–Nash–Moser theory for -div(a∇u)=0, bounded measurable uniformly elliptic `a`, d ≥ 3: local boundedness, weak Harnack,
   Harnack, Hölder (`linfty_subsolution_DeGiorgi_normalized`, `weak_harnack`, `weak_harnack_on_ball`, `harnack`,
   `harnack_of_homogeneousWeakSolution`, `holder_Moser`, `holder_Moser_of_homogeneousWeakSolution`).
   93 Lean files, 2.67 MB, 47,781 lines; toolchain **v4.29.0-rc6**. No copyright/Authors header in any of the 93 files
   (credit only in README). README: sorry-free, axiom-free; my grep of all files: 0 `sorry`, 0 `axiom`.
2. **General-theory modules** (setting `E = EuclideanSpace ℝ (Fin d)`, `[NeZero d]`; namespace `DeGiorgi`):
   * `DeGiorgi/SobolevSpace/{WeakDerivatives,Witnesses,Approximation,PositivePartPrelude}.lean` (≈2.6k lines): `HasWeakPartialDeriv`,
     `HasWeakGrad`, `HasWeakDiv`, `MemW1p`/`MemW1pWitness`, `MemH1`, `MemW01p`/`MemH01`; smooth-compact-support approximation
     (`exists_smooth_compactSupport_W1p_approx_univ`, `exists_smooth_W1p_approx_of_supportedWitness`, `memW01p_of_memW1p_of_tsupport_subset`).
   * `WholeSpaceSobolev.lean` (462): `sobolev_smooth`, `sobolev_of_approx` (Gagliardo–Nirenberg–Sobolev, 1 ≤ p < d, constant `C_gns`);
     `SobolevPoincare.lean` (771): `poincare_unitBall_W1p_public`, `sobolev_poincare_unitBall`; `Poincare.lean` (1771);
     `SobolevChainRule.lean` (935): `sobolev_chain_rule`; `StampacchiaTruncation.lean` (810): `stampacchia_1d`, `weakGrad_ae_eq_zero_on_zeroSet`,
     `du_bois_reymond`, `w11_ae_eq_ac_representative`.
   * `Oscillation/{BMO,Campanato,LocalJohnNirenberg}.lean` (537 + 1223 + 2067): `john_nirenberg`, `john_nirenberg_iteration`,
     `vitali_covering_lemma`, `campanato_implies_holder`, `holder_implies_campanato`, `HasCampanatoBound`.
   * `WeakFormulation/{BilinearForm,CoefficientOperator,ExistenceTheory,...}` (≈2.9k): `weakProblem_exists`,
     `weakProblem_exists_of_divergenceData`, `dirichletProblem_exists_of_divergenceData` (Lax–Milgram existence on H₀¹(Ω), Ω bounded open, `EllipticCoeff`).
   * `LpFunctionToolkit.lean` (446): `memLp_of_tendsto_eLpNorm`, `ae_eq_of_tendsto_eLpNorm_sub`, pi-component Lp lemmas.
   * `BallExtension*`, `UnitBallApproximation*`, `BallScaling`, `FiniteCover`, `Localization` (ball extension/rescaling machinery).
   * Paper-specific (low): `DeGiorgiIteration`, `MoserIteration`, `Crossover`, `Supersolutions`, `Holder`, `Harnack`, `WeakHarnack`
     (the DGNM proof proper; ≈19k lines).
3. **Chapters / overlap / verdict**
   * Sobolev weak-derivative + approximation + chain rule + Stampacchia: chapter Sobolev. No overlap with our `AnalysisBase/Sobolev`
     (ours is torus/box/cylinder only). Overlaps EllipticPDE (H₀¹, Lax–Milgram, Sobolev embedding) and the ERL/CG/CKN versions. **High** (best-aligned with Mathlib types).
   * Campanato ↔ Hölder, John–Nirenberg, Vitali: chapter Holder. Duplicated in ERL. **High/medium** (use one).
   * `weakProblem_exists` (Lax–Milgram for -div(a∇u)=f on bounded Ω): chapter Elliptic. Direct overlap with EllipticPDE's Lax–Milgram; **medium** (cross-check only).
   * DGNM iteration/Harnack (elliptic Harnack, Hölder): chapter Elliptic. Duplicates ERL (ERL also gives explicit Λ-dependence, all d via planar case). **Medium** (keep ERL's or this one, not both).
   * Our `Lp/Vitali.lean`, `Lp/KolmogorovRiesz.lean`: no overlap with the above (they are about Vitali convergence / compactness, not covering).

### 1.2 scottnarmstrong/EllipticRegularityLean  (Armstrong, Kuusi, Loher; manuscript "Elliptic Regularity")
1. **Result**: full Lean formalization of the manuscript: functional inequalities, harmonic functions, monotonicity formulas, Schauder, CZ,
   Meyers/Gehring, De Giorgi–Nash–Moser, sharpness examples, Green function bounds, parabolic (Cauchy problem, parabolic Harnack, Nash–Aronson).
   1,498 Lean files in the library (2,108 incl. statements/Challenges), 13.0 MB (tree), toolchain **v4.35.0-rc2**. PDEFoundation alone is
   167,789 lines (counted); EllipticRegularity is roughly 2.2 MB (**inferred** ≈50–60k lines). Header: only 3 files have
   "Copyright (c) 2026 Scott Armstrong, Tuomo Kuusi, Amélie Loher"; 1,495 files have none (README credits the three). README and my grep:
   0 `sorry`, 0 `axiom` in the libraries (each `Challenges/*` file has one intentional `sorry` filled by a `Solution.lean`).
   `RESULTS.md` is an exact map from manuscript item to declaration (very useful as a porting index).
2. **General-theory modules** (setting `Vec d = Fin d → ℝ`, own Euclidean norm/ball; namespace `PDE`):
   * `PDEFoundation/Sobolev/` (55,498 lines): `WeakDerivative` (`WeakTestFunction`, `HasWeakPartialDerivOn`, `HasWeakGradientOn`, 1,036 lines incl. Algebra/Linear/Product),
     `W1p/` (12.3k; `W1pFunction`, product, composition, truncation, level sets, zero boundary, convex-domain approximation/smoothing),
     `H1/` (9.5k; `H1Function`, `H10Function`, `h1FunctionEquivW1pFunction`, Hilbert-space graph model, `closedGradientDirichletOperator`, Poincaré, truncations),
     `Cutoff/`, `OneDimensional/`, and `Inequalities/` (7.8k).
   * Inequalities: `PDE.exists_sobolev_constant` (1 ≤ p < d), `PDE.sobolev_inequality_sharp_p_one`, `PDE.exists_convexSobolevPoincare_constant`,
     `PDE.exists_poincare_adjustmean_constant`, `PDE.exists_nash_constant`, `PDE.exists_trudinger_constant`, `PDE.exists_johnNirenberg_constant`,
     `PDE.gaussian_poincare`, `PDE.Bombieri.bombieri_giusti`, `PDE.exists_bombieri_bound`, Riesz-potential bounds on convex domains
     (`abs_sub_integralAverage_ae_le_riesz`, `volume_setOf_le_rieszPotentialOne`).
   * `PDEFoundation/FunctionalInequalities/` (4.6k): `PDE.isoperimetric_inequality`, `PDE.prekopa_leindler`, `PDE.brunn_minkowski`,
     `PDE.exists_campanato_characterization_constant`.
   * `PDEFoundation/Sobolev/Trace/` (16,095): `PDE.trace_inequality`, `PDE.trace_right_inverse`, `PDE.trace_space_characterization`
     (bounded connected open Ω with C¹ boundary, 1<p<∞, trace in Besov B^{1-1/p}_{p,p}; includes extension/flat-shift machinery in `Trace/Extension`).
   * `PDEFoundation/Measure/` (18.7k) and `Geometry/` (4.4k): Vitali-type cover, uncentered ball maximal function weak type
     (`PDE.volume_set_lt_uncenteredBallMaximal_le`), dyadic boxes/stopping, affine/convex normalisation, Lp helpers.
   * `PDEFoundation/Analysis/Inequalities` (6.3k; John–Nirenberg on cubes and balls) and `Analysis/Newtonian` (7.3k: Newtonian kernel and potential,
     `newtonKernel_hasFDerivAt`, `newtonKernelJacobian_holder`, `eq_newtonPotential_of_laplacian_eq_div`, `exists_newtonPotential_weakTypeOne`, constant-matrix versions).
   * `PDEFoundation/Regularity/` (4.5k): oscillation decay → Hölder representative (`exists_holderRepresentative_of_essOsc_decay`), Campanato machinery, field Hölder norms.
   * `PDEFoundation/Euler/` (7.0k): mollifiers on Lp / weak gradients / periodic, Osgood–Gronwall lemmas, torus Fubini (feeds `PDE.yudovich_uniqueness`).
   * `EllipticRegularity/CalderonZygmund` (3.6k): `exists_calderonZygmund` (W^{1,p}, p ≥ 2, coefficients Λ-close to identity), `exists_calderonZygmund_identity`,
     `exists_torus_cz`, `exists_localLaplacianLp_constants`; `EllipticRegularity/Schauder` (2.3k): `exists_schauderCalpha_constant`,
     `exists_continuousCoefficientCalpha_constant`, `exists_schauderC1alpha_constant` (perturbative: measurable `a` small perturbation of identity, or continuous `a`); `Meyers` (4.2k): `exists_meyers_constants`, `exists_gehring_constant`;
     `Energy` (3.3k): Caccioppoli, hole-filling `exists_holeFilling_constant`, planar Hölder; `Holder` (2.2k); `MaximumPrinciple/Weak.lean` (370);
     `DeGiorgi/` (99 files, 538 KB): `exists_deGiorgi_holder_constant`, `exists_localMaxPrinciple_constant`, `exists_expansionOfPositivity_constant`,
     `exists_moserLocalMax_constant`, `exists_weakHarnack_constant`, `exists_harnack_constant`, `exists_moser_holder_constant`, `exists_crossover_constants`;
     `Ch4/` (139 files, 819 KB): Green function (`greenDirichlet`, `greenMaxPrinciple`, `greenExists`, `greenDecay`, `greenD3`) and sharpness examples (`meyers_example`, `guerra_sharp_example`, `harnack_sharp_example`).
   * `EllipticRegularity/Parabolic/` (343 files, 2.9 MB): `ParH1Function`, `IsParabolicWeakSolution`, `parabWeakSlice`, `parabEnergy`, `parabCaccioppoli`,
     Cauchy problem on ℝ^d×[s,T] for -div(a∇u) with measurable a(x,t): `cauchyExistence` (via a Lions-type construction in `Cauchy/Lions`), `cauchyUniqueness`,
     `cauchyEnergyIdentity`, `cauchyL1Contraction`, `cauchyMass`, `cauchyPositivity`, `cauchyDuality`; `parabWeakHarnack`, `parabLocalHarnack`,
     `nashAronsonUpper`, `onDiagLower`, `nashAronsonLower`, `nashAronsonKernel`. (No drift term: coefficient class is `ParCoeffField d = Vec d × ℝ → Mat d`.)
   * Low / paper-specific: `PDEFoundation/Monotonicity` (24k; Almgren, three-sphere, Friedland–Hayman, Alt–Caffarelli–Friedman, Poon), harmonic function pointwise bounds,
     sharpness counterexamples, Yudovich.
   * Absent (checked by grep): Rellich–Kondrachov compactness (the "Rellich" files are the Rellich *identity*), Lax–Milgram by name (it uses a Hilbert-graph/closed-operator route),
     Fredholm theory, interior H²/difference-quotient regularity, extension operators for W^{1,p} on domains other than the trace-lifting one.
3. **Chapters / overlap / verdict**
   * `Sobolev/WeakDerivative, W1p, H1, Cutoff` → Sobolev. No overlap with ours (torus/cylinder only); overlaps EllipticPDE (H¹/H₀¹ on bounded Ω, weak derivatives) and DG/CG/CKN. **High** (largest, most polished ℝ^d Sobolev layer; but Vec d sup-norm model).
   * `Sobolev/Inequalities` (Sobolev, Poincaré, Nash, Trudinger, Gaussian Poincaré) → Sobolev/Holder: overlaps EllipticPDE (Sobolev/Morrey/Gagliardo–Nirenberg embeddings), partly ours (`BoxPoincare`, `CylinderPoincare`, `TorusPoincare` are different settings). **High**.
   * `Trace/` → Sobolev/Domains: EllipticPDE lists "extension operator", not a Besov trace theorem. Complements. **High** (general C¹ domains; 16k lines though).
   * `FunctionalInequalities` (Prékopa–Leindler, Brunn–Minkowski, isoperimetric) → Transport/GeometricMeasure/Convex; none in ours. **High** for Transport (Prékopa–Leindler/BM underpin displacement-convexity arguments; **inferred** relevance), Mathlib status of PL/BM unknown (**inferred**: not in Mathlib).
   * `Campanato`, `Regularity/`, `Analysis/Inequalities/JohnNirenberg`, `Measure/` maximal function and covering → Holder/Lp. Overlap: EllipticPDE's Campanato (direct duplicate), DG's Campanato/JN. **High/medium**.
   * `Schauder`, `CalderonZygmund`, `Analysis/Newtonian` → Elliptic. Complements EllipticPDE (which has interior H²/C^∞, not W^{1,p}/Schauder). **High** but both results are *perturbative* (a ≈ constant/identity or continuous), not full-variable-coefficient Schauder.
   * `Meyers`, `Energy` (Caccioppoli, hole-filling), `DeGiorgi`, `Ch4/GreenFunction*`, `MaximumPrinciple/Weak` → Elliptic. Weak maximum principle duplicates EllipticPDE; the rest complements. **High** (Harnack, Hölder, Green function bounds are the standard inputs of Fokker–Planck/MFG regularity).
   * `Parabolic/` (Cauchy problem, energy, L¹ contraction, mass conservation, positivity, duality, Harnack, Nash–Aronson) → Parabolic/FokkerPlanck/TimeSpaces. Nothing comparable in ours. **High** (closest thing to Fokker–Planck foundations found; caveat: no drift/first-order term, ℝ^d whole space, Vec d model).
   * `Monotonicity`, sharpness examples, Yudovich: **low/paper-specific**. `Euler` mollifier/Osgood parts: **medium**.

### 1.3 scottnarmstrong/CoarseGraining  (Armstrong & Kuusi)
1. **Result**: quenched stochastic homogenization above a minimal scale (coarse-grained ellipticity; renormalization), isotropic uniformly elliptic case
   (`homogenization_quenched_minimal_scale`, `homogenizationComparison_uniformEllipticity`). 1,607 Lean files, 26.6 MB, ≈570k lines (README: 569,567 lines), toolchain **v4.35.0-rc2**.
   Header: "Copyright (c) 2026. All rights reserved." on the few files that have one (4 of 562 checked-out); no names. README: no `sorry`/custom `axiom`, axioms audited in `Homogenization/Meta/AxiomsAudit.lean`.
   **README does not mention Schauder** (I read the full README and `CORRESPONDENCE.md`); it mentions "finite-exponent cube Calderón–Zygmund estimates, finite-exponent Sobolev and fractional-Sobolev infrastructure". No Schauder file or text found in the tree or in the checked-out Homogenization/{Sobolev,Besov,Ambient,Geometry,PDE,Probability}. Schauder lives in EllipticRegularityLean (§1.2).
2. **General-theory modules** (setting `Vec d`, plus triadic cubes `TriadicCube d`; namespace `Homogenization`):
   * `Homogenization/Sobolev/` (405 files, 132,298 lines): `WeakDerivatives.lean` (`HasWeakPartialDerivOn`, `HasWeakGradientOn` – same names as ERL), `W1p/` (27 files, 8.7k: definitions,
     convolution Lp, global mollifier Lp, inward mollification, dilation/translation, zero-trace closure), `H1/` (10 files), `Truncation/`, `Foundations/` (243 files, 85k: Poincaré on W^{1,p} and mean-zero,
     difference quotients (`euclideanForwardDifferenceQuotient`…, `DifferenceQuotientH1`), coercive H¹/H₀¹ forms, Hodge decomposition, cube Poisson problem, odd reflection).
   * **Cube Calderón–Zygmund** `Sobolev/Foundations/CubeCalderonZygmund/` (86 files, 26,780 lines): finite-p W^{1,p} gradient estimates for the Dirichlet/Neumann Laplacian on cubes via good-λ and Vitali; `CubeDirichletH2/`
     (`cubeDirichletH2RegularityExact`) and `CubeNeumannW22CZ/` (64 files, 25.9k: `cubeNeumannW22Regularity`): H²/W^{2,q} regularity on cubes by reflection. CORRESPONDENCE.md marks these "partial".
   * **Fractional Sobolev** `Sobolev/Fractional/` (80 files, 22,243 lines): Gagliardo kernel/seminorms (`gagliardoKernel_*`), W^{s,p} on cubes and ℝ^d, K-functional/continuous interpolation, smooth density, localization/translation; Besov comparisons.
   * **Besov** `Besov/` (51 files, 15,486 lines): triadic positive/negative Besov seminorms, duality, localization, multiscale Poincaré (`fractionalSobolevVsBesovSeminorms`, `h1_fullVectorPoincare`, `positiveBesovLocalize`, `gradientToFunctionBesovScale_from_h1`).
   * **Probability** `Probability/` (72 files, 26,653 lines): `efronStein_pi` (Efron–Stein on finite products, bounded observables), Rosenthal inequality with Bennett kernel
     (`IndependentSums/Rosenthal`, e.g. `integral_abs_finsetSum_pow_rpow_inv_le_rosenthal_polynomial_of_iIndepFun_of_integral_eq_zero`), Γ_σ / Ψ_σ stretched-exponential Orlicz-type concentration for independent sums
     (`IndependentSums/{GammaSigma,PsiSigma,...}`, `WeakOrlicz`), regular random coefficient fields, stationarity/rescaled laws.
   * `Ambient/`, `Geometry/` (4.1k: triadic cubes, partitions, convex domains), `PDE/` (3.2k: weak solutions, Dirichlet/Neumann RHS, harmonic functions on cubes).
   * Low / paper-specific: `Deterministic/` (269 files, coarse Caccioppoli/Poincaré), `CoarseGraining/`, `HighContrast/`, `Renormalization/`, `Book/` (545 files), `Examples/`.
3. **Chapters / overlap / verdict**
   * Cube CZ + H² regularity on cubes → Elliptic (cube domains only; relevant to our `Domains/Box*`). Partial complement to EllipticPDE interior H² (that is local/general Ω; this is global on a cube by reflection). **Medium** (sizeable 50k lines, special geometry).
   * Fractional Sobolev + Besov → Sobolev/Holder. No fractional Sobolev in ours. **Medium-high**; useful only if the book needs W^{s,p}/Besov (trace spaces, H^{-1/2}); cube-based so porting to general domains is non-trivial.
   * `Probability` (Efron–Stein, Rosenthal, Γ_σ concentration) → Stochastic. No overlap with ours. **Medium-high** for the Stochastic chapter *if* needed for concentration of empirical measures / particle systems (**inferred**; check that Mathlib lacks Efron–Stein).
   * Sobolev/Foundations Poincaré (mean-zero, W^{1,p}, zero trace), difference quotients, Hodge: **medium** (duplicates ERL Poincaré; difference quotients are *not* in ERL and are the key to interior H² regularity, so they complement ERL and may duplicate EllipticPDE).
   * Note: CG is the dependency of CoarseDeGiorgi, HighContrastHomogenization and (a vendored subset of) AVAnomalousDiffusion; it is *not* a dependency of ERL.

### 1.4 scottnarmstrong/CoarseDeGiorgi  (Armstrong, Avelin, Kuusi, Turpeinen; arXiv:2610.11879)
1. **Result**: De Giorgi–Nash–Moser (local boundedness, weak Harnack, Harnack) for symmetric coefficients with no upper/lower ellipticity bound, controlled by a Besov-type "coarse ellipticity ratio" Θ, d ≥ 3, plus sharpness examples.
   1,092 Lean files, 5.6 MB (**inferred** ≈100k lines), toolchain v4.35.0-rc2. Imports `CoarseGraining` (pinned commit) instead of redefining Sobolev. Header: none seen in the sample (first lines are `module`/imports); README only. README: no `sorry`/axiom claim checked here (comparators `CoarseDeGiorgiAudit`).
2. **General modules**: `Foundations/` (133 files: `ChainRule`, `FractionalSobolev` incl. unit-cube extension/reflection and surface embedding, `Iteration/{Dyadic,HoleFilling,Decay}`, `PoincareW11*`, `QuadraticForm`),
   `Whitney/` (96), `Weighted/` (61), `NegSobolev/` (38), `LowerFractional/` (34), `Harnack/` (115), `Endpoint/` (100), `SharpnessExamples/` (104).
3. **Verdict**: everything is tied to the weighted energy space H¹_a and the coarse-ellipticity hypothesis: **low/paper-specific**. Only `Foundations/Iteration` (dyadic/hole-filling decay lemmas) and `FractionalSobolev` (extension on unit cube) are generic, and the latter duplicates CG. Not recommended for porting unless degenerate-coefficient Harnack is wanted.

### 1.5 scottnarmstrong/HighContrastHomogenization  (Armstrong, Kuusi, Loher; arXiv:2609.27647)
1. **Result**: polynomial-scale entry into small contrast for high-contrast stationary coefficients; algebraic convergence, quantitative Dirichlet homogenization, correctors, Liouville. 1,579 Lean files, 18.8 MB, README ≈380k lines, toolchain v4.35.0-rc2, depends on CoarseGraining. Header "Copyright (c) 2026 Scott Armstrong, Tuomo Kuusi, Amélie Loher … Authors: …" (3-line Mathlib style, seen in HCPoly/Setup). README: no sorry/axiom, comparators in `HCPolyAudit/`.
2. **General modules**: none of its own at the level we care about (`HCPoly/{Provider(1179 files),Entry(265),Analytic,Geometry,Annealed,Consistency,Frozen,Setup}` are all homogenization-specific).
3. **Verdict**: **low/paper-specific** (stochastic homogenization renormalization). Possibly a Stochastic-chapter reference only.

### 1.6 scottnarmstrong/CaffarelliKohnNirenberg  (Armstrong with Vicol; Navier–Stokes CKN + Leray existence)
1. **Result**: Caffarelli–Kohn–Nirenberg partial regularity for suitable weak solutions of 3D Navier–Stokes, and existence of suitable Leray–Hopf solutions on ℝ³ (Theorems A–C plus six Leray results). 1,820 Lean files, 19.6 MB, toolchain v4.35.0-rc2. Header: `-- Copyright (c) 2026 Scott Armstrong and Vlad Vicol.` (305 files) / `… Scott Armstrong.` (36); all 341 checked files have a header. README: no axioms beyond the standard three, no unfinished proofs.
2. **General-theory modules** (hard-wired to ℝ³ = `Vec3` and ℝ³×ℝ parabolic points; namespace `CKN`): `CKN/Foundation/` (300 files, ≈85.7k lines):
   * `Euclidean/` (25.0k): Marcinkiewicz interpolation weak(1,1)+strong(2,2)→(p,p) (`interpolation_weak11_strong22`, explicit constant), Hardy–Littlewood maximal function (`Maximal/`), Hedberg pointwise estimate and order-one Hardy–Littlewood–Sobolev (`rieszPotentialOne_hls`), Hörmander kernel condition (`hormander_integral_bound`), second Newtonian derivatives / Riesz transforms (`RieszSecond*`), CZ operator Lp extension (`LpExtension*`), pressure Hessian L² (`HessianL2`), spatial heat-kernel multiplier bounds.
   * `Sobolev/` (12.3k; weak derivatives, H¹, W^{1,p}, mollification), `Sobolev translation/mollify files`, `RellichBalls*` (Rellich–Kondrachov on balls in ℝ³), `GagliardoNirenberg` (L^{10/3}), `SobolevEmbeddingR3`.
   * `Harmonic/` (13.7k: interior estimates, Liouville, Weyl, mean value, Newtonian potential), `Heat/` (8.3k: heat kernel, fundamental solution, backward potential, Gaussian bounds), `Parabolic/` (14.6k: parabolic balls/cylinders, Campanato↔Hölder `CampanatoHolder*`, Morrey, parabolic Vitali covering, maximal), `Measure/` (slicing, layer cake).
   * Rest (`Core` 501 files, `Leray` 643, `Pressure` 138, `Setting` 139): Navier–Stokes-specific.
3. **Chapters / overlap / verdict**: all constants and statements are dimension 3 (inferred-from-names and read in `Hormander`, `HLS`, `Interpolation`, `GagliardoNirenberg`). Interpolation, maximal-function, Campanato-Hölder and Rellich-on-balls blocks are *general theorems stated for d = 3*; useful only as proof templates for the Lp chapter. Overlaps: Marcinkiewicz and maximal also in HRS (general doubling spaces) and ERL; Rellich overlaps EllipticPDE's Rellich. **Medium for proof templates; low as direct ports** (d=3). The parabolic Campanato–Hölder and heat-kernel Gaussian bounds are **medium** for the Parabolic chapter.

### 1.7 scottnarmstrong/EscauriazaSereginSverak
1. **Result**: Escauriaza–Seregin–Šverák L^{3,∞} regularity/backward uniqueness for 3D NS and Ladyzhenskaya–Prodi–Serrin uniqueness/smoothing. 1,013 files, 9.9 MB, v4.35.0-rc2; depends on CKN (Lake dependency). Header `-- Copyright (c) 2026 Scott Armstrong.` README: standard axioms only.
2. **Modules**: `ESS/Linear` (337 files: Carleman inequalities with Gaussian weights, unique continuation, backward uniqueness for |∂_t w + Δw| ≤ c(|∇w|+|w|) on a half-space in ℝ³), `Endpoint` (275), `PartV` (123), `LPS` (249). Statements read: `ESS.backwardUniqueness` uses `Vec3`.
3. **Verdict**: **low/paper-specific**. The Carleman/backward-uniqueness block is a general parabolic theorem but stated in ℝ³ half-space; skip.

### 1.8 scottnarmstrong/CIVAxisymmetric  (Constantin–Ignatova–Vicol result; Armstrong & Vicol)
1. **Result**: regularity of asymptotically axisymmetric 3D Navier–Stokes solutions with analytic forcing. 415 files, 4.9 MB, v4.35.0-rc2; depends on CKN. Header `-- Copyright (c) 2026 Scott Armstrong and Vlad Vicol.`
2. **Modules**: `CIV/Analysis` (26 files, 171 KB: Arzelà–Ascoli C¹, Gronwall variable, Kato regularization, DivCurl, SobolevSix etc., all small ℝ³ utilities), rest NS-specific (Axis, Closure, Comparison, Zoom…).
3. **Verdict**: **low/paper-specific**.

### 1.9 amelieloher/hoermander-rothschild-stein  (Armstrong & Loher)
1. **Result**: Hörmander hypoellipticity theorem; Rothschild–Stein W^{k,p}/C^{k,α} estimates for sums of squares of Hörmander vector fields; lifting to free nilpotent groups; BCH/Chow–Rashevskii/ball-box geometry; heat kernel and two-sided Gaussian bounds on Carnot groups; Poincaré, parabolic Harnack, Hölder, elliptic Harnack for divergence-form operators in horizontal derivatives. 4,775 Lean files, 18.9 MB (README: ≈4,800 files), v4.35.0-rc2. Header `-- Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.` on all 1,232 checked files. README: only propext/Classical.choice/Quot.sound, no sorry.
2. **General-theory modules** (namespaces `Hormander`, `RothschildStein`, `HeatKernel`):
   * `RothschildStein/H2/` (208 files, 13,737 lines): harmonic analysis on **locally doubling metric measure spaces** (`LocDoubling X`, `DoublingPatch X`, abstract `[MetricSpace X]`): Vitali (`Vitali.lean`), maximal function (`MaximalBasic/Weak/Endpoint`), Marcinkiewicz (`Marcinkiewicz.lean`, `OperatorInterpolation`), Calderón–Zygmund decomposition (`LocDoubling.calderon_zygmund_decomposition_of_volume_lower`), truncated singular integral operators and Lp/weak (1,1) bounds, Hölder/Campanato spaces (`campanatoSeminorm`, `MemCampanato`, `HolderSpaces`, `Krein*`), fractional integrals (Hedberg), principal values, kernel classes.
   * `Hormander/A` (1,956 lines): Fourier transform on Schwartz space, Sobolev scale H^s via Bessel potentials (`besselSymbol`, `Lambda`, `schwartzSobolevNorm`, `SobolevSpace N s`), mollifiers, L¹ ⊂ H^{-m}, smooth representatives; `Hormander/B` (7,813): operators of order m on Schwartz space, Peetre inequality, extension to tempered distributions.
   * `HeatKernel/Semigroup` (3,468): Lax–Milgram resolvent of a closed form, functional calculus, L² heat semigroup; `HeatKernel/Form` (8,331): closed energy form, chain rule/truncations, local energy domains; `HeatKernel/Poincare` (7,158), `HeatKernel/Sobolev` (6,125), `HeatKernel/Moser` (29,613: Caccioppoli, Moser iteration, logarithmic estimates, Bombieri–Giusti, parabolic/elliptic Harnack, Hölder), `HeatKernel/Gaussian` (4,194: Davies, Gaussian bounds), `HeatKernel/Kernel` (503 KB).
   * `RothschildStein/G2` (homogeneous groups), `G1`, `G3`, `G4`, `H1`, `H3`, `L1`, `P1`, `P2`, `Distribution`: sub-Riemannian/nilpotent geometry – **low** for us.
3. **Chapters / overlap / verdict**
   * `H2` (CZ/Vitali/maximal/Campanato/Marcinkiewicz in abstract doubling metric measure spaces) → Lp/GeometricMeasure: the most reusable *abstract* harmonic-analysis block found (not tied to ℝ^d); partial overlap with Mathlib (Vitali, Hardy–Littlewood maximal – inferred), ERL (Vitali, weak maximal) and CKN (d=3). **High/medium**: heavy (13.7k lines) but general. 
   * `Hormander/A` (H^s via Bessel potentials on ℝ^N, mollifiers): → Sobolev. A Fourier-side Sobolev scale; complements the weak-derivative Sobolev layers. **Medium** (our current Sobolev chapter is torus Fourier based; this is the ℝ^N analogue).
   * `HeatKernel/Semigroup`+`Form` → Parabolic/FokkerPlanck: abstract closed-form → resolvent → heat semigroup via Lax–Milgram and functional calculus; tied to Carnot-group energy forms (`Horizontal*` files) but the generic half (`CoerciveFormSolutions`, `FormResolvent`, `RealFunctionalCalculus`, `ScaledResolvent*`, `Euler approximation`) looks abstract (**inferred** from names; verify). **Medium**.
   * `HeatKernel/Moser`+`Gaussian`: Moser/Harnack/Hölder/Davies-type Gaussian bounds, but stated for X_i fields on Carnot groups, not ℝ^d (the Euclidean case X_i=∂_i is not stated). Duplicates ERL (Bombieri–Giusti, Harnack, Nash–Aronson, Hölder). **Low-medium** (paper-specific setting).
   * Hörmander hypoellipticity, RS lifting, BCH, ball-box: **low/paper-specific**.

### 1.10 scottnarmstrong/A-free-measures  (De Philippis–Rindler theorem)
1. **Result**: structure of 𝒜-free measures: polar(μ) ∈ wave cone a.e. on the singular part (`polar_mem_waveCone`), Alberti rank-one theorem (`polar_lebesgueSingularPart_eq_tensor`), BD polar structure, normal currents, converse of Rademacher (`absolutelyContinuous_of_ae_differentiableAt`), metric currents ≪ Lebesgue (`absolutelyContinuous_of_isAKMass`). 411 files, 2.19 MB (43,324 lines in `AFree/`), v4.35.0-rc2; **depends on EllipticRegularityLean** (for `exists_newtonPotential_weakTypeOne`). No copyright/Authors header in any of the 381 checked files. README: standard axioms, no sorry.
2. **General modules** (setting `Vec d = Fin d → ℝ`, `VectorMeasure (Vec d) (ι → ℝ)`; namespace `AFree`):
   * `AFree/Harmonic/` (3,706): Hörmander–Mihlin multipliers and their weak-type (1,1) bound (`exists_weakTypeOne_of_hormander` in `WeakTypeKernel.lean`, `Fourier/Multiplier`, `Symbol/LittlewoodPaley`, dyadic kernel pieces); `Analysis/` (1,722: bump functions, compact convolution, `Fava`, `StrongConstancy`, wave cone).
   * `AFree/Measure/` (1,627): vector-measure total variation, polar decomposition, Lebesgue decomposition, mollification, concentration, doubling; `AFree.Defs.Finite` builds on `MeasureTheory.VectorMeasure.Variation.SignedMeasure`.
   * `Rademacher/` (3,861: Lipschitz differentiability, Alberti–Marchese frames, converse Rademacher), `Curves/` (9,923), `MetricCurrents/` (5,216: Ambrosio–Kirchheim), `TopCurrents/` (2,787), `Paper/` (610 KB), `Algebra/KVec` (744: k-vectors).
3. **Chapters / verdict**: Hörmander–Mihlin weak (1,1) → Lp/FunctionalAnalysis (**medium**; a third copy of the CZ weak-type principle; but it is the one stated for arbitrary d and Fourier multipliers). Alberti rank-one / polar decomposition of vector measures → BoundedVariation/GeometricMeasure (**medium**: it is the structure theorem for D^s u of BV functions (**inferred**: BV is not defined explicitly in the repo; the theorem is stated for 𝒜-free measures, gradient being the case 𝒜=curl)). Metric currents, Curves, k-vectors: **low** for MFG. Overlap with our `BoundedVariation/` (only 83 lines, `Examples`, `Spec/BoundedVariation/Basic`): none.

### 1.11 scottnarmstrong/LiebThirring  (Armstrong & Loher)
1. **Result**: stability of matter (Lieb–Thirring kinetic inequality with Rumin constant, Baxter inequality, ionization bound, thermodynamic limit, Thomas–Fermi). 870 files, 4.1 MB, v4.35.0-rc2. Header "Copyright (c) 2026 Scott Armstrong, Amélie Loher … Authors: Scott Armstrong, Amélie Loher" on all 108 checked files. README: standard axioms, no sorry.
2. **General-ish modules** (ℝ³ = `Position`): `Analysis/` (1,974 lines: Hardy inequality via Fourier (`lintegral_coulomb_le_of_fourier`, regularised Hardy weights), fundamental solution of Δ, weak harmonic ⇒ 0 with decay (`weak_harmonic_eq_zero`), Laplacian maximum principle on balls (`le_of_laplacian_eq_zero_on_closedBall`)), `Fourier/`, `Sobolev/` (27 files: Lipschitz integration by parts, weak derivatives on product configuration spaces, Fourier characterisation of H¹).
3. **Verdict**: **low/paper-specific** (quantum many-body; ℝ³, N-particle configuration spaces). The Hardy and weak-Weyl lemmas are generic but small; not worth a dependency.

### 1.12 scottnarmstrong/AVAnomalousDiffusion  (Armstrong & Vicol, arXiv:2305.05048)
1. **Result**: anomalous dissipation for a Hölder C^α divergence-free drift on [0,1]×T² built from shear flows; also uniform Hölder-in-time regularity. 1,708 files, 13.0 MB, v4.35.0-rc2; vendors a subset of CoarseGraining (`Homogenization/{Ambient,Geometry,Multiscale,Sobolev}`, 25 files). Headers: `-- Copyright (c) 2026 Scott Armstrong and Vlad Vicol.` (190 of 203 checked), `… Scott Armstrong and Tuomo Kuusi.` (13). README: standard axioms, no sorry.
2. **General-ish modules** (all T², `Fin 2`): `AVenhance/Infra/Torus` (Fourier calculus on `UnitAddCircle`², 1,146 lines), `Infra/Heat` (periodic heat semigroup by Fourier multipliers, Schauder-like frozen estimates; 3,696), `Infra/Parabolic/FourierGalerkin` + `WeakUniqueness` (Fourier–Galerkin existence for ∂_tθ + b·∇θ = κΔθ with divergence-free b and weak uniqueness; 20,908 lines), `Infra/Classical` (Galerkin, commutators), `Infra/FaaDiBruno` (Faà di Bruno for flows/transport, 25 files), `Infra/Ergodic` (H^{-1} ergodic averages), `Infra/Cutoff`.
3. **Chapters / overlap / verdict**: → TimeSpaces/Parabolic/FokkerPlanck on the **torus**, which is our own setting (`Sobolev/Torus*`, `Domains/Torus*`). Direct overlap in spirit with ours (`TorusFourier`, `TorusPoincare`, `TorusDifferenceQuotients`), but fixed d=2 and a divergence-free drift, so porting to general d is a rewrite. **Medium** (the Galerkin + weak-uniqueness scheme is a template for torus FP existence; the specifics are **low**).

### 1.13 scottnarmstrong/AVAnomalousRegularization  (Armstrong & Vicol)
1. **Result**: anomalous regularization of passive scalars up to Obukhov–Corrsin exponent (builds on AVAnomalousDiffusion). 1,661 files, 58.7 MB (largest by far), v4.35.0-rc2. Header `-- Copyright (c) 2026 Scott Armstrong and Vlad Vicol.` (all 28 checked). README: standard axioms, no sorry.
2. **General-ish**: `AVRegularity/External/Campanato/{Holder,Representative}` (parabolic Campanato ⇒ Hölder on ℝ×T², 871+ lines), `External/FourierCarrierParseval`, `External/Peano/HalfLine`, `Analysis/Convolution` (kernel commutators on the torus), `Sobolev/` (8 files, factorial-shift Sobolev norms on T²), `Wellposed/Existence` (905). The rest (Construction 177 files, CycleWords 190, CycleComparison 202, Proofs 208 …) is paper-specific.
3. **Verdict**: **low** (everything torus T² and paper-specific). The parabolic Campanato→Hölder argument is a template, but ERL/CKN already carry general versions.

## 2. Duplication across the repos (choose one best version)

| Topic | Where it is defined / proved | Notes and suggested pick |
|---|---|---|
| Weak derivative / W^{1,p} / H¹ / H₀¹ on open sets of ℝ^d | ERL `PDE.HasWeakGradientOn`, `H1Function`, `H10Function`, `W1pFunction` (Vec d); CG `Homogenization.HasWeakPartialDerivOn` (Vec d, same names as ERL); DG `HasWeakPartialDeriv`, `MemW1pWitness` (EuclideanSpace); CKN `CKN.Foundation.Sobolev` (Vec3); HRS `RothschildStein.S` (W^{k,p}_X); LT `Sobolev/WeakDerivative` (ℝ³ configuration space); AVAD/AVAR (T²); AVAD vendored copy of CG's Sobolev | At least 7 independent definitions. Best base: ERL for completeness/ecosystem (traces, truncation, product, mollification, convex domain approximation); DG if you want `EuclideanSpace` and Mathlib balls. CG and ERL share naming but are not the same code. |
| Mollifiers / smooth approximation of W^{1,p} | ERL `Measure/UnitBallVectorMollification`, `Euler/Mollify*`, `Sobolev/W1p/ConvexApprox`; CG `Sobolev/W1p/{GlobalMollifierLp,ConvolutionLp,InwardMollification*}`; DG `SobolevSpace/Approximation` (ContDiffBump); CKN `WeakDerivMollify`, `SpaceTimeMollifier`; HRS `Hormander/A/Mollifier`; AF `Measure/Mollify`; AVAR `Analysis/Convolution` | 7 versions. DG's uses Mathlib bump-function convolution directly (smallest). ERL's includes convex-domain (inward) smoothing needed for Poincaré/trace. |
| Sobolev / Gagliardo–Nirenberg inequality | ERL `exists_sobolev_constant`, `sobolev_inequality_sharp_p_one`, `exists_nash_constant`; DG `sobolev_smooth`, `sobolev_of_approx`; CKN `SobolevEmbeddingR3`, `GagliardoNirenberg` (d=3); CG `sobolevLadderExponent_*` (iteration only) | ERL (all d, p=1 sharp + 1≤p<d). |
| Poincaré / Sobolev–Poincaré | ERL (convex, adjusted mean, zero boundary, Gaussian); DG (unit ball); CG (`PoincareW1p`, mean-zero, zero trace, cubes); HRS (`HeatKernel/Poincare`, Carnot balls); CoarseDeGiorgi (`PoincareW11*`) | ERL for general convex domains. |
| Campanato ⇔ Hölder | ERL `exists_campanato_characterization_constant`; DG `campanato_implies_holder`/`holder_implies_campanato`; CKN `Parabolic/CampanatoHolder*` (parabolic ℝ³); HRS `H2/Campanato*`, `HolderSpaces` (doubling spaces); AVAR `External/Campanato` (parabolic on ℝ×T²) | Elliptic: ERL or DG. Abstract metric-measure version: HRS. |
| John–Nirenberg | ERL `exists_johnNirenberg_constant` (cube + ball), DG `john_nirenberg` (+ local) | Either; DG's is simpler; ERL's is stated in explicit constant form. |
| Vitali covering, maximal function, weak (1,1), Marcinkiewicz | ERL `Measure/BallMaximalWeak`, `CompactBallCoverEstimate`; DG `vitali_covering_lemma`; CKN `Euclidean/{Maximal,Interpolation}` (d=3); HRS `H2/{Vitali,Maximal*,Marcinkiewicz}` (doubling spaces); AF `Harmonic` (Hörmander–Mihlin); Mathlib has Vitali and Hardy–Littlewood (**inferred**; check before porting any) | HRS `H2` is the most general; first check Mathlib. |
| Calderón–Zygmund | ERL `exists_calderonZygmund` (W^{1,p}, p ≥ 2, near-identity coefficients), `exists_newtonPotential_weakTypeOne`; CG cube W^{1,p}/W^{2,q} CZ (good-λ); CKN Riesz transforms/Hörmander (d=3); HRS `H2` (doubling spaces); AF `exists_weakTypeOne_of_hormander` (any d) | Four unrelated proofs. For ℝ^d elliptic use ERL; for abstract kernels HRS/AF. |
| Lax–Milgram / weak Dirichlet problem | DG `weakProblem_exists`; ERL `closedGradientDirichletOperator`, `greenDirichlet`; HRS `HeatKernel/Semigroup`; CG `Coercive*`; EllipticPDE (planned port) | EllipticPDE already covers Lax–Milgram; avoid re-porting. |
| De Giorgi–Nash–Moser (Hölder, Harnack) | DG (d ≥ 3, normalised forms); ERL (explicit Λ, d ≥ 2 incl. planar, plus sharpness); HRS (Carnot, parabolic); CoarseDeGiorgi (degenerate coefficients) | ERL (strongest quantitative statements, parabolic version too). DG's compile surface is smaller (47k vs ~hundred k). |
| Bombieri–Giusti lemma | ERL `Bombieri.bombieri_giusti`; HRS `HeatKernel/Moser/BombieriGiusti*` | ERL. |
| Hardy–Weyl type facts (weak harmonic ⇒ smooth/zero, max principle on ball) | LT `Analysis/{WeakHarmonic,MaximumPrinciple}`, ERL `PDE.Harmonic*`, `EllipticRegularity/MaximumPrinciple/Weak`, CKN `Harmonic/Interior*` | ERL; EllipticPDE has a maximum principle already. |
| Torus Fourier / heat semigroup | AVAD `Infra/{Torus,Heat}`, AVAR `Analysis/Convolution`, ERL `Euler/Torus*`, ours `Sobolev/Torus*`, `Domains/Torus*` | Ours already exists; AVAD's is d=2 only. |
| Newtonian potential / fundamental solution | ERL `Analysis/Newtonian`, CKN `Harmonic/Newtonian*`, LT `Analysis/FundamentalSolution*`, AF (depends on ERL's) | ERL (general d, constant-matrix version). |
| Vendored copies | AVAD vendors part of CG's Homogenization; ERL's `Challenges/*` and CG's `Audit/*` are Mathlib-only re-statements of the headlines | The Challenge files are a free Mathlib-only specification for fidelity checks. |

## 3. Cross-repo summary table, ranked by value to Lean4MFG

Verdict key: H = high, M = medium, L = low/paper-specific. "Lines" are counted lines of the named directory (or marked "inferred").
Setting key: Vd = `Fin d → ℝ` with custom Euclidean norm; Ed = `EuclideanSpace ℝ (Fin d)`; R3 = hard-wired ℝ³; T2 = torus T².

| Rank | Block (repo / path) | Chapter | Setting | Lines | Overlap | Verdict |
|---|---|---|---|---|---|---|
| 1 | ERL `EllipticRegularity/Parabolic/{Cauchy,Energy,Caccioppoli,WeakHarnack,Nash*}` + `ParabolicDef`/`CauchyDef`: parabolic weak solutions, `cauchyExistence/Uniqueness/EnergyIdentity/L1Contraction/Mass/Positivity/Duality`, parabolic Harnack, Nash–Aronson | Parabolic, FokkerPlanck, TimeSpaces | Vd, ℝ^d×[s,T], measurable a(x,t), no drift | 343 files, 2.9 MB (inferred ≈55k) | none in ours; EllipticPDE is elliptic only | **H** |
| 2 | ERL `PDEFoundation/Sobolev/{WeakDerivative,W1p,H1,Cutoff,OneDimensional}` + `Inequalities` (Sobolev, Poincaré, Nash, Trudinger, John–Nirenberg, Gaussian Poincaré) | Sobolev, Holder | Vd | ≈ 40k | EllipticPDE (H¹, embeddings), DG/CG/CKN variants | **H** |
| 3 | ERL `EllipticRegularity/{DeGiorgi,Energy,Meyers}` + `Ch4/{GreenFunction,GreenDecay}`: De Giorgi/Moser Hölder, Harnack, weak Harnack, Meyers/Gehring, hole-filling, Green function existence and bounds | Elliptic | Vd, Euclidean balls | ≈ 25–30k (inferred from 1.4 MB) | EllipticPDE lacks these; DG duplicate | **H** |
| 4 | ERL `PDEFoundation/Sobolev/Trace` (+Extension): `trace_inequality`, `trace_right_inverse`, `trace_space_characterization` | Sobolev, Domains | Vd, bounded connected C¹ domain | 16,095 | EllipticPDE "extension operator" complements | **H** |
| 5 | ERL `FunctionalInequalities` + `Analysis/Inequalities`: Prékopa–Leindler, Brunn–Minkowski, isoperimetric, Campanato, sharp p=1 Sobolev, John–Nirenberg | Transport, GeometricMeasure, Holder | Vd | ≈ 11k | Campanato duplicates EllipticPDE; PL/BM none in ours | **H** (PL/BM) / **M** (rest) |
| 6 | ERL `EllipticRegularity/{Schauder,CalderonZygmund}` + `Analysis/Newtonian`: perturbative Schauder C^{0,α}, C^{1,α}, W^{1,p} CZ, Newtonian potential weak (1,1) | Elliptic | Vd | ≈ 13k | EllipticPDE has interior H²/C^∞ only | **H/M** (perturbative form) |
| 7 | DG `SobolevSpace/*`, `WholeSpaceSobolev`, `SobolevPoincare`, `SobolevChainRule`, `StampacchiaTruncation`, `Oscillation/Campanato+BMO`, `WeakFormulation` | Sobolev, Holder, Elliptic | Ed (Mathlib-native), v4.29 | ≈ 14k of 47.8k | duplicates ERL; Lax–Milgram duplicates EllipticPDE | **M/H** (best if Ed is preferred; requires 6-version Mathlib bump) |
| 8 | HRS `RothschildStein/H2`: Vitali, maximal, Marcinkiewicz, CZ decomposition and operators, Campanato/Hölder in locally doubling metric measure spaces | Lp, GeometricMeasure | abstract metric measure space | 13,737 | Mathlib (Vitali/HL maximal, inferred), ERL, CKN | **M/H** |
| 9 | CG `Probability`: `efronStein_pi`, Rosenthal (Bennett kernel), Γ_σ/Ψ_σ concentration, Orlicz-type tails | Stochastic | general probability spaces / finite products | 26,653 | none in ours | **M/H** (if Stochastic chapter needs concentration) |
| 10 | CG `Sobolev/Fractional` + `Besov`: Gagliardo seminorms, W^{s,p}, interpolation, triadic Besov, duality, multiscale Poincaré | Sobolev, Holder | Vd, cubes | 22,243 + 15,486 | none in ours | **M** |
| 11 | CG `Sobolev/Foundations/{CubeCalderonZygmund,CubeDirichletH2,CubeNeumannW22CZ,DifferenceQuotient*,Hodge}`: W^{1,p}/W^{2,q}/H² regularity on cubes; difference quotients | Elliptic, Domains | Vd, cubes | ≈ 60k | partial EllipticPDE (interior H²) | **M** |
| 12 | HRS `Hormander/A` (+B): Fourier/Bessel Sobolev scale H^s on ℝ^N, mollifiers, tempered-distribution operators | Sobolev | EuclideanSpace-like `Carrier N` | 1,956 (+7,813) | none in ours | **M** |
| 13 | HRS `HeatKernel/{Semigroup,Form}`: closed form → Lax–Milgram resolvent → L² heat semigroup (abstract part) | Parabolic, FunctionalAnalysis | abstract + Carnot | 3,468 + 8,331 | EllipticPDE Lax–Milgram | **M** (verify abstractness) |
| 14 | AF `Harmonic` + `Measure`: Hörmander–Mihlin weak (1,1), vector measures: total variation, polar, Lebesgue decomposition; Alberti rank-one | Lp, BoundedVariation | Vd | 3,706 + 1,627 | none in ours | **M** |
| 15 | AVAD `Infra/{Parabolic,Heat,Torus}`: Fourier–Galerkin existence and weak uniqueness for advection–diffusion on T² | TimeSpaces, FokkerPlanck (torus) | T2 | ≈ 25.7k | torus infrastructure already in ours | **M/L** (d=2 and divergence-free drift) |
| 16 | CKN `Foundation/Euclidean`: Marcinkiewicz, Hedberg/HLS, Hörmander kernel, Riesz transforms; `RellichBalls`; `Parabolic/CampanatoHolder`; `Heat/` | Lp, Parabolic | R3 | ≈ 25k + 14.6k + 8.3k | HRS/ERL/EllipticPDE (Rellich) | **L/M** (d=3 only) |
| 17 | ERL `PDEFoundation/Euler` (mollifier Lp, Osgood–Gronwall, torus Fubini) | FixedPoints, Domains | Vd | 6,995 | partly ours | **M/L** |
| 18 | CoarseDeGiorgi `Foundations/{FractionalSobolev,Iteration}`, `Whitney`, `Weighted` | Elliptic (degenerate) | via CG | ≈ 150k (inferred) | CG duplicates | **L** |
| 19 | ERL `PDEFoundation/Monotonicity` (Almgren, ACF, Poon) | Elliptic | Vd | 24,040 | none | **L** |
| 20 | HighContrastHomogenization, ESS, CIVAxisymmetric, LiebThirring, AVAnomalousRegularization | n/a | R3/T2/probabilistic | very large | none | **L** |

## 4. Porting notes (all inferred unless stated)

* Whole-directory ports are dominated by module-system rewrites and by the `Vec d` sup-norm model. For ERL/CG, a reusable bridge `Vec d ≃ EuclideanSpace ℝ (Fin d)` (norm/ball transport; ERL's own `HilbertVec.lean`, `EuclideanNorm.lean` in `PDEFoundation/Ambient` are the existing bridges) would let us state the book chapters in Mathlib-native terms while reusing proofs.
* ERL and CG contain *full* dependency closure inside themselves (CG for stochastic homogenization is much more than needed; ERL's `PDEFoundation` is self-contained and the cleanest dependency boundary: statement modules `Ch1Statements/…` are single-theorem files that each import their `*Proof` module, so single results can be extracted with their import closure via `RESULTS.md`).
* Risk of duplicate work: EllipticPDE (planned port) already covers Lax–Milgram, Gårding, Fredholm, Rellich, interior H²/C^∞, Campanato, extension, Morrey/Gagliardo–Nirenberg, maximum principles. From the survey, those items in ERL/DG/CG/CKN/HRS should be treated as cross-checks rather than ports. Genuinely complementary blocks are the parabolic Cauchy theory, De Giorgi–Nash–Moser/Meyers/Green function bounds, W^{1,p}-CZ/Schauder (perturbative), the Besov trace theorem, Prékopa–Leindler/Brunn–Minkowski, fractional Sobolev/Besov, Efron–Stein/Rosenthal, and abstract doubling-space harmonic analysis.
* Authorship/attribution: ERL, CG and DG files carry no author names (README-only credit); CKN/AV*/HRS/LT carry named copyright lines (Armstrong; Armstrong & Vicol; Armstrong & Loher; Armstrong, Kuusi, Loher), which differ from our header convention ("Authors: Diogo Gomes"). A port needs a deliberate attribution policy (cf. the LpSpaces memory note).

## 5. Which version should prevail (owner rule: most general = weakest hypotheses, strongest conclusion)

Only statements I actually read are compared; anything else is marked "not compared". Mathlib and our library count as sources.

1. **Sobolev inequality (GNS).**
   * Mathlib has `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq` (C¹, compact support, any finite-dim normed space, 1 ≤ p < d, general measure `μ` Haar). DG `sobolev_smooth` is only a wrapper of it on `EuclideanSpace` with constant `C_gns d p` (no new content).
   * DG `sobolev_of_approx`: u, G measurable, approximated in L^p by C^∞_c φₙ with ∇φₙ → G in L^p; conclusion ‖u‖_{p*} ≤ C_gns·‖|G|‖_p, 1 ≤ p < d, `E = EuclideanSpace`, whole space only.
   * ERL `exists_sobolev_constant`: single C(d) valid for all p ∈ [1,d), d ≥ 2; (a) every `W1pFunction univ p` (no approximation hypothesis), constant C·p(d−1)/(d−p) (explicit p-dependence, sharp at p→d); (b) any open U with `HasSupportedSmoothApproximation` (i.e. W₀^{1,p}-type) with the same constant. Plus `sobolev_inequality_sharp_p_one` with the sharp isoperimetric constant (d·ω_d^{1/d})⁻¹.
   * **Prevails: ERL** (strictly stronger: W^{1,p}(ℝ^d) with no approximating sequence hypothesis, explicit p-dependent constant, U-version, sharp p=1). Rebuild its base case on Mathlib's GNS rather than ERL's own `SobolevWholeSpace*` where possible (reduces lines). Caveat: ERL is in `Vec d` with custom norm and `d ≥ 2`; the U ⊆ ℝ^d version needs the bridge to `EuclideanSpace`.
2. **Campanato ⇔ Hölder.**
   * DG: `campanato_implies_holder` (any ball B(x₀,R), 0<α≤1, hypothesis `HasCampanatoBound` on balls inside B(x₀,R), conclusion Hölder representative on B(x₀,R/2) with constant C(d,α)·C_camp); `holder_implies_campanato` (0<α, no upper bound α≤1 needed, Hölder on B(x₀,R) ⇒ seminorm ≤ C_hold·2^α). Radius R arbitrary, but Hölder constant dependence on α not explicit.
   * ERL `exists_campanato_characterization_constant`: both directions in one statement for 0<α≤1, unit ball normalisation (B(0,1/2) from radii r<1/4 centred in B(0,1/2)), constant C·α⁻¹·K with explicit 1/α blow-up (sharp as α→0); requires only `IntegrableOn u` on B(0,1). Uses L¹ oscillation `|u − avg|`.
   * **Prevails: ERL for the quantitative α-dependence (C/α), DG for generality of the ball (arbitrary centre/radius, no unit-ball normalisation) and for use of Mathlib balls.** Neither dominates; the cleanest route is to take DG's scale-free statement and add ERL's α⁻¹ constant (scaling makes them equivalent, inferred). HRS `H2/Campanato*` is the strictly more general *metric-measure-space* version (doubling spaces, not read in statement form → **not compared**); it would prevail if a general-measure statement is wanted, within our rule ("general measures where no geometry enters": Campanato is geometric via balls, so ℝ^d version suffices).
3. **John–Nirenberg.** ERL `exists_johnNirenberg_constant`: any d ≥ 1, any Euclidean ball B(x,R), hypothesis BMO-type bound M only for sub-balls with closure inside B (weaker than a global BMO hypothesis, which is exactly what is needed locally), conclusion integrability of u **and** exponential distribution bound with constant C(d) independent of x,R,u,M. DG `john_nirenberg` (+`LocalJohnNirenberg`, 2,067 lines) is the same theorem in `EuclideanSpace` (statement not read: **not compared**). **Prevails: ERL** on what I read (conclusion includes integrability; constant explicit-in-scale); re-check DG's statement before discarding.
4. **Poincaré / Sobolev–Poincaré.** ERL: convex domains (`exists_convexSobolevPoincare_constant`, `exists_poincare_adjustmean_constant`), zero-boundary Poincaré on arbitrary bounded open sets (`ZeroBoundaryPoincare`), Gaussian Poincaré. DG: unit ball only (`poincare_unitBall_W1p_public`, `sobolev_poincare_unitBall`; scaling lemmas give balls). CG: cubes. HRS: Carnot balls. **Prevails: ERL** (convex domains ⊇ balls and cubes; hypotheses weakest). Our own `Sobolev/BoxPoincare`, `CylinderPoincare`, `TorusPoincare` stay since they are in other settings.
5. **Lax–Milgram / weak Dirichlet problem.** DG `weakProblem_exists`: bounded open Ω, d ≥ 2, `EllipticCoeff` (bounded measurable, uniformly elliptic), RHS an arbitrary linear functional bounded by the gradient L² norm, conclusion existence of a weak solution in H₀¹ (the statement says "existence and uniqueness" in the docstring but the theorem is ∃ only). Mathlib has an abstract Lax–Milgram (`IsCoercive.continuousLinearEquivOfBilin`, inferred). HRS `FormResolvent` abstracts to closed forms. **Prevails: the abstract Hilbert-space Lax–Milgram (Mathlib/HRS-style closed form) plus a thin elliptic wrapper**; DG's theorem is the least general (bounded Ω, d ≥ 2, H₀¹ only). EllipticPDE's version should be compared with this rule when both are in front of us (I have not seen it).
6. **De Giorgi–Nash–Moser.** DG: d ≥ 3, normalised/rescaled forms; Hölder/Harnack/weak Harnack on balls. ERL: `exists_deGiorgi_holder_constant`, `exists_harnack_constant`, `exists_weakHarnack_constant` with explicit Λ-dependence, planar case `exists_planarHolder_constant` (d=2) so all d ≥ 2 covered, also parabolic Harnack/Nash–Aronson, plus proof of sharpness of the exponents. CoarseDeGiorgi generalises to *degenerate/unbounded* symmetric coefficients with a Besov-type condition Θ (d ≥ 3, symmetric only), which is strictly more general than uniform ellipticity for symmetric `a`, but at a very high cost (≈100k lines, depends on CG). **Prevails: ERL** for what we need (all d ≥ 2, quantitative, elliptic + parabolic, nonsymmetric `a` allowed in ERL's weak-solution class — inferred from `ParCoeffField`/`CoeffField` not requiring symmetry; verify). CoarseDeGiorgi's result is stronger only for degenerate symmetric coefficients, which the MFG book does not need (inferred).
7. **Calderón–Zygmund / weak (1,1).**
   * ERL: W^{1,p}, p ≥ 2, only for coefficients within Λ-perturbation of the identity (or constant matrix), balls; weak (1,1) for ∇ of the Newtonian potential.
   * CG: cubes, finite p, Laplacian, Dirichlet/Neumann boundary (global on a cube).
   * AF `exists_weakTypeOne_of_hormander`: any d, any Fourier multiplier satisfying Hörmander–Mihlin conditions; the broadest of the weak-type results.
   * HRS `H2`: locally doubling metric measure spaces, kernels with size/cancellation conditions; the broadest abstract framework (statement not read, **not compared**).
   * **Prevails: for "weak (1,1) of singular integrals" HRS `H2` (most general setting, containing ℝ^d with Lebesgue measure) if its hypotheses really reduce to the standard CZ kernel conditions (verify); AF as the Fourier-multiplier special case; ERL's perturbative W^{1,p} estimate is a different theorem (it concludes a PDE estimate), so it is kept regardless.**
8. **Mollification / smooth approximation of weak derivatives.** DG: ℝ^d (Ed), whole space and compactly supported witnesses; ERL: includes inward mollification on convex domains and the Lp/weak-gradient closure statements; CG: also inward mollification with Lp convergence of weak gradients. Hypotheses: DG needs a compact-support witness inside Ω, ERL/CG need convexity (or star-shapedness) of the domain to approximate up to the boundary. **Prevails: ERL ≈ CG on domains (up to boundary for convex Ω); DG on whole space/compact subsets (minimal hypotheses, shortest proofs).** A single statement "u ∈ W^{1,p}(Ω) ⇒ mollification uₑ → u in W^{1,p}_loc(Ω)" for arbitrary open Ω is the most general local form and is what DG's `Approximation` effectively gives (inferred); the domain-boundary versions are separate theorems.
9. **Vitali covering / maximal function.** Mathlib (Vitali, Hardy–Littlewood maximal, inferred) is for general doubling / metric measure spaces and should prevail over ERL's ball-specific `PDE.volume_set_lt_uncenteredBallMaximal_le`, DG's `vitali_covering_lemma` (Ed, five-fold balls) and CKN's d=3 version, unless the Mathlib version lacks the weak-type constants (verify before porting).
10. **Bombieri–Giusti.** ERL `PDE.Bombieri.bombieri_giusti` (Euclidean sets) vs HRS cylinder/Carnot versions. Statements not read: **not compared**; default ERL since our setting is ℝ^d, but check whether ERL's is stated for a general family of sets (then it already covers HRS's).
11. **Weak/Weyl harmonic and maximum principle.** LT `weak_harmonic_eq_zero` (ℝ³, decay at infinity), `le_of_laplacian_eq_zero_on_closedBall` (E = finite-dim Euclidean `E`, from its definition — the lemma is stated for a general finite-dimensional space `E`, not just ℝ³), ERL `EllipticRegularity/MaximumPrinciple/Weak` (weak maximum principle for divergence-form operators in H¹ — the weak-solution version, strictly stronger than the classical C² Laplacian version in LT). **Prevails: ERL's weak maximum principle** (weaker regularity hypotheses, variable coefficients); LT's decay-at-infinity Liouville-type lemma is complementary.
12. **Torus Fourier/heat/Galerkin.** Ours (`Sobolev/Torus*`, general d) vs AVAD/AVAR (d=2 only). **Ours prevails** by generality.
13. **Newtonian potential.** ERL (general d, constant matrix `M`, smoothness, representation, weak (1,1)) vs CKN (d=3), LT (ℝ³). **ERL prevails.**
14. **Efron–Stein, Rosenthal.** Only in CG; `efronStein_pi` requires *bounded* measurable F on finite products (hypothesis could be weakened to L², a strictly stronger statement). If ported, state it for F ∈ L² or prove the bounded case then extend (inferred possible by truncation); check Mathlib first for variance tools.

Summary of the rule's outcome: ERL is the default winner for Sobolev inequalities, Poincaré, John–Nirenberg, DGNM and weak maximum principle; Mathlib's own theorems should replace any re-proved base case (GNS for C_c¹, Vitali, maximal function); DG wins only on conventions (EuclideanSpace) and scale-free Campanato; HRS/AF are the most general for singular integrals; the abstract Lax–Milgram is more general than every PDE-specific wrapper.
