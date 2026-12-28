# Lean code quality audit, 16 December 2026

Scope: `lean/` and the paper packages on `main` at `5964866d4`, 1,728 files and 18,882 declarations. It looks for refactors, simplifications and departures from good practice. It does not judge whether statements are right. It follows `2026-12-01-refactor.md`, whose twenty queue items have all landed.

**No project module was rebuilt and no Lean file was changed.** Mathlib's environment linters were run on the four libraries from `main`'s compiled files. They were not run on the paper packages. No refactor below has been tried, so line savings are counts of repeated text, not results.

Marks: **checked** means compared in the source or reported by a linter. **inferred** means matched by text only, so read both before acting.

## Summary

| Measure | Value |
|---|---|
| Declarations with the same statement and proof in two or more files | 186 groups, 240 extra copies, 3,032 lines |
| of those groups, with a file added since 2 December | 104 groups, 1,998 lines |
| Further long blocks repeated inside different theorems | about 1,400 lines in nine pairs |
| Files over 1,000 lines | 29, the largest 2,079 |
| Proofs of 100 lines or more, 200 or more, 400 or more | 720, 146, 18 |
| Environment linter findings | AnalysisBase 339, PDEBase 57, MFG 1, NumericsBase 0 |
| Lines over 100 columns | 192, in 51 files |

Duplicates are counted only for declarations of at least three lines, and leave out every `Spec/` copy.

## A. Duplication

### A1. Hamilton-Jacobi helpers (checked: statement and proof identical up to the name)

49 groups, 82 extra copies, 1,251 lines touch `PDEBase/HamiltonJacobi`. File comments say why: "Helpers restated from `DiscountedCellEstimates.lean` (where they are private)".

| Helper | Copies | Files, under `PDEBase/HamiltonJacobi` unless given |
|---|---|---|
| `isSupergradient_sub_const`, `isSubgradient_sub_const` | 5 each | `CellProblemExistence`, `EffectiveHamiltonian`, `DiscountedCellEstimates`, `AlmostPeriodicDiscounted`, `HomogenizationRate/Discounted` |
| `discounted_comparison` (37 lines), `lipschitz_of_discounted_subsolution` (23) | 3 each | `EffectiveHamiltonian`, `DiscountedCellEstimates`, `HomogenizationRate/Discounted` |
| `norm_le_of_isSupergradient_lipschitz` (30) | 3 | `EffectiveHamiltonian`, `AlmostPeriodicDiscounted`, `HomogenizationRate/Discounted` |
| `discounted_rate_of_cell_solution_bound` (51) | 2 | `DiscountedCellEstimates`, `HomogenizationRate/Discounted` |
| `hasGradientAt_radial_barrier` (76), `hasFDerivAt_norm_sub_sq` (22) | 2 and 3 | `AnalysisBase/Convex/SupergradientLipschitz`, `MaximalSubsolutionFormulas/LocalLipschitz`, and for the second `Convex/QuadraticSupConvolutionDifferentials` |
| `cauchyValue_lipschitz_close_to_init` (67) | 2 | `Control/LaxOleinikSemigroup`, `Control/LaxOleinikLipschitz` |
| `exists_subseq_locally_uniform` (66) | 2 | `PeriodicHomogenization`, `PeriodicHomogenizationExistence` |
| `superlinear_of_uniform`, `fenchel_ineq_hamiltonian`, `lagrangianOfHamiltonian_lower_bound` | 3 each | `CauchyValueViscosity`, `DiscountedLagrangianViscosity`, `Control/DiscountedLagrangianValue` |

Fix: one public `DiscountedCellTools` module below `EffectiveHamiltonian` for the first four rows. The sub- and supergradient lemmas are general, so they belong in `AnalysisBase/Convex`. For the rest, drop `private` in the first file and delete the later copy.

### A2. Long blocks repeated inside different theorems (checked: identical lines)

| First | Second | Shared | Suggested step |
|---|---|---|---|
| `perronSupremum_isViscositySolution` (`PerronCauchy:130`) | `perronLipSupremum_isViscositySupersolution` (`PerronCauchyExistenceBump:151`) | 196 | extract the bump-function contradiction as one lemma on a family closed under maxima; the second file imports the first |
| `recovery_lemma` (`RecoveryLemmaMain:116`, GomesRicciardi2026) | `recovery_sequence` (`RelaxationSequence:56`) | 229 | derive one from the other, or both from a lemma giving the sequence; the second file imports the first |
| `integral_pi_partialDeriv_eq_zero` (`Domains/TorusModel:305`) | `..._c1` (`Sobolev/CylinderGreen:170`) | 195 | the C¹ version has the weaker hypothesis: move it into `TorusModel` and get the smooth version by `of_le`. No note or challenge names the smooth lemmas |
| `staticViscosity_comparison` (`StaticComparison:51`) | `..._of_modulus` (`StaticComparisonModulus:148`) and `..._of_lipschitz_right` (`StaticComparisonLipschitz:64`) | 188 and 110 | one lemma for the penalised maximiser and its estimates; only the final estimate on `H` differs |
| `finite_action_dual_data` (`PointwiseDual:336`, GomesRicciardi2026) | `finite_action_real` (`ReverseFinite:45`) | 130 | shared lemma in a file both import |
| `eLpNorm_spaceTimeSmooth_sub_le`, `totallyBounded_valueMap_image` (`CylinderRellich`) | the `_top` versions (`CylinderRellichEndpoint`) | 127 | state the approximation step for a general error bound |
| compact-operator lemmas (`CompactOperators`, real scalars) | `..._rclike` (`CompactComplements`) | about 115 | have `CompactOperators` import the `RCLike` versions and specialise (inferred) |

### A3. Papers that keep a copy of what the library now has (checked)

| Paper file | Library file | Identical declarations |
|---|---|---|
| `AshrafyanGomes2026/DualityAbstract` | `AnalysisBase/Lp/NormingField` | 11, 158 lines |
| `GomesUcer2026/MaximalIStableSeq` | `AnalysisBase/Lp/MonotoneBoundedLimit` | 2, 43 lines |
| `GomesRicciardi2026/MassSlicesTime` | `AnalysisBase/Sobolev/WeakTimeDerivativePrimitive` | 4, 30 lines, and two more with changed proofs |
| `GomesUcer2026/MaximalLub` | `AnalysisBase/Lp/EssentialSupSequence` | 3, 17 lines, and three definitions |
| `AshrafyanGomes2026/RelaxedRiesz`, `RelaxedRepresent` | `FunctionalAnalysis/VectorRiesz`, `VectorRieszOpen` | about 130 shared lines |

The paper packages already require the library, so the paper can import these and delete its copy. The harvest step should end with that deletion.

### A4. Already in Mathlib (checked: statements compared)

| Ours | Lines | Mathlib |
|---|---|---|
| `rpow_add_le_add_rpow_of_le_one` (`FokkerPlanck/PowerIteration:84`) | 27 | `Real.rpow_add_le_add_rpow`, the same statement |
| `measure_le_ofReal_integral_of_eq_one` (`Lp/RadonWeakConvergence:33`) | 21 | `MeasureTheory.Integrable.measure_le_integral` |
| `ofReal_integral_le_measure_of_support_subset` (`Lp/RadonWeakConvergence:53`) | 18 | `MeasureTheory.integral_le_measure` |
| `neg_add_of_ne_bot` (`Convex/FenchelRockafellarCore:36`) | 20 | `EReal.neg_add (.inl hx) (.inr hy)` |
| `dist_le_of_mem_uIcc`, `dist_le_of_mem_uIcc_left` (`Hyperbolic/WaveDuhamel:52`, `Domains/RectangleCalculus:55`) | 25 | `Real.dist_right_le_of_mem_uIcc` |
| `signed_apply_eq_posPart_sub_negPart` (`BoxBVCompactnessDefectFaces:126`) | 11 | `SignedMeasure.apply_eq_posPart_real_sub_negPart_real` |
| `mutuallySingular_map_embedding` (`Domains/CubeTorusCylinderMeasure:145`) | 11 | `MeasurableEmbedding.mutuallySingular_map` |
| `measurePreserving_subtype_comap` (`Sobolev/PotentialRepresentation:36`) | 9 | `MeasureTheory.measurePreserving_subtype_coe` |

TauCeti has these, but library code may reach it only through `Interface/`, so each needs an interface entry first: `abs_det_le_opNorm_pow` (24 lines), `HolderOnWith.of_dist_le`, `rpow_lintegral_le_measure_univ_rpow_mul` (our `lintegral_rpow_le_measure_mul`, 34), `ContDiff.lintegral_enorm_comp_add_sub_rpow_le` (our `lintegral_translate_sub_le`, 31), `EReal.neg_coe_sub` (16).

### A5. Definitions

- The lattice vector `toLp 2 (fun i => (k i : ℝ))` has seven definitions: `lat` (`CylinderPeriodicExtension`), `latticeVec` (`AubrySet/PeriodicBump`), `latVec` (`EulerLagrangeHamiltonian`, `TorusMorrey`, `TorusSobolevEmbedding`), `freqVec` (`TorusHsEmbedding`), `intVec` (`EvaluationCones`). Put one in `Domains/TorusModel`.
- `max 0 (min t T)` is `clampT` in two places and `clampTime` in a third. Mathlib's `Set.projIcc` may serve (inferred).
- `AnalysisBase.Interface` aliases `TauCeti.HolderSpace` in both `Holder` and `Sobolev/WholeSpace`. The Newtonian kernels are aliased in both `AnalysisBase/Interface/NewtonianKernel` and `PDEBase/Interface/Potential`. Keep one of each.
- 110 files declare a private `E`, `Eu`, `Euc` or similar for `EuclideanSpace ℝ (Fin n)`. Harmless, but one scoped notation isn't allowed in the library, so agree on one name.

## B. Checks that no gate makes

1. **Environment linters.** They ran on all four libraries in about three minutes from compiled files, and found 397 items: 396 for unused arguments and one for a simp lemma not in normal form (`Torus.norm_const`). None of the statements is a syntactic tautology. 295 of the 396 are instance arguments only, most of them brought in by `variable` lines. 25 are contracts whose spare hypothesis follows the source. About 76 are helper lemmas with a hypothesis that can simply go, for example `0 < T` or `0 < h`.
2. **`set_option linter.unusedSectionVars false`** is in 285 files, 136 of them in GomesUcer2026 and 74 in GomesRicciardi2026. It turns off the warning that would catch the 295 above.
3. **Silenced hypotheses.** `have _ := h` or `let _ := h` hides an unused hypothesis from the linters in 40 files. In a contract that is fine with a comment. In a helper, delete the hypothesis.
4. **Warnings are lost.** A module restored from Lake's artifact cache has no log, so the build shows warnings for only about 490 of the 1,735 modules. Those show 279, of which 87 are uses of names that Mathlib has deprecated (`if_pos`, `dif_pos`, `if_neg` most often). Clear those before the next Mathlib upgrade.

## C. Proof and file structure

- **Longest proofs.** 18 are 400 lines or more. Start with the ones that contain reusable steps: `stationary_evansAronsson_grad_u_linfty_bound` (681; the estimates (6.12) and (6.13) and the Moser iteration are separate lemmas), `timeDependent_mfg_div_flux_l1_bound` (617; its mass conservation and bound on `∫ |u(0)|` are separate), `subsolution_control_bound` (626).
- **Files over 1,500 lines:** `PDEBase/Parabolic/HeatDuhamel` (2,079), `MFG/Weak/CrossEstimates` (1,813), `MFG/TimeDependentExistence/FirstOrderEnergy` (1,570). Split points are in the 1 December audit. Eight more are between 1,480 and 1,499 lines, just under the refusal limit.
- **Heartbeats.** 33 raised limits, 29 of them in `Sobolev/Lipschitz*`, and 12 at 4,000,000, twenty times the default. The comments name `Lᵖ` coercions. Try naming the coerced functions as variables, with their measurability, in one lemma before the estimates.
- **`backward.isDefEq.respectTransparency`** is set in 20 files, nearly all bounded variation and vector Riesz. It is a compatibility switch that a later Lean may remove, so find the one or two definitions that need it.
- **Unused private declarations:** 27, 278 lines, listed below.
- **Redundant options.** `set_option autoImplicit false` or `relaxedAutoImplicit false` is in 545 library files although `lakefile.toml` sets both.
- **Docstrings.** 3,249 of 14,509 public declarations have none. `preflight --all` names the 64 that matter most, since notes refer to them.
- **Names.** `tran_theorem_1_16`, `tran_lemma_1_48` and five like them say where a result is printed, not what it says.

## D. Looked at, and fine

- No `sorry`, `TODO`, `aesop`, `refine'` or `λ`, three `erw`, and no raised limit in the papers.
- Layering: no library file imports a paper, `AnalysisBase` imports no later library, and `PDEBase` imports neither `NumericsBase` nor `MFG`.
- 927 public declarations are used nowhere and named in no note or challenge. Nearly half are the headline results their own file announces, and the 214 `*-CONTRACT` tasks cover that backlog. They are not dead code.
- The two large-oscillation theorems with six unused hypotheses are wrappers of `..._of_le_oscillation`, which lacks them. `fenchel_rockafellar` and its companions are the same case.
- FerreiraGomesUcer2025 `SimplePower/`: thin wrappers.
- `import Mathlib` everywhere is the project's present rule.

## Suggested order

1. A1, then A4 and the unused private declarations. Small and independent, and none changes a contract.
2. A3, one branch for each paper.
3. A2, starting with `TorusModel` and `PerronCauchy`.
4. B1 as a report in `check`, against a recorded baseline, so that only new findings fail. Add to `preflight` a refusal of a new declaration whose statement and proof already exist elsewhere, which would have stopped 104 of the 186 groups.
5. C, with each Mathlib upgrade or whenever a file is next opened.

Any change to a module that audited notes depend on may invalidate their audits. Run `mfg.py audits-at-risk` on each branch.

## Unused private declarations (inferred: the name occurs once in its file; those with an attribute such as `@[simp]` are left out)

- `matMulVec_add`, `AnalysisBase/Convex/LegendreCharacterizationLemmas/Basic.lean:32`, 6 lines
- `translate_add`, `AnalysisBase/FunctionalAnalysis/AlmostPeriodic.lean:50`, 7 lines
- `int_subset_set`, `AnalysisBase/GeometricMeasure/BrunnMinkowski.lean:47`, 4 lines
- `volume_int`, `AnalysisBase/GeometricMeasure/BrunnMinkowski.lean:59`, 7 lines
- `flip_vol`, `AnalysisBase/GeometricMeasure/BrunnMinkowski.lean:104`, 5 lines
- `flip_set`, `AnalysisBase/GeometricMeasure/BrunnMinkowski.lean:108`, 10 lines
- `flip_int`, `AnalysisBase/GeometricMeasure/BrunnMinkowski.lean:117`, 10 lines
- `reflexive_l1_univ_fin_zero`, `AnalysisBase/Lp/L1NotReflexive.lean:83`, 50 lines
- `reflexive_l1_empty`, `AnalysisBase/Lp/L1NotReflexive.lean:134`, 16 lines
- `splitHigh_aestronglyMeasurable`, `AnalysisBase/Lp/MaximalFunction.lean:586`, 9 lines
- `torusMeasure_eq_volume`, `AnalysisBase/Sobolev/TorusFourier.lean:27`, 7 lines
- `torusMeasure_eq_volume`, `AnalysisBase/Sobolev/TorusFourierCoefficients.lean:25`, 7 lines
- `nonempty_mesh_zero`, `NumericsBase/FiniteElements/MeshGeometry.lean:632`, 19 lines
- `mul_le_of_le_div_succ`, `PDEBase/Control/AubryLoopsLocal.lean:112`, 7 lines
- `isNonAnticipating_mono_right`, `PDEBase/Control/DifferentialGameDPP.lean:182`, 6 lines
- `norm_add_sq_sub_norm_sq`, `PDEBase/Elliptic/GreenFunction.lean:96`, 6 lines
- `measurableSet_box`, `PDEBase/Elliptic/TorusCalderonZygmund.lean:114`, 6 lines
- `embed1D_symm_apply`, `PDEBase/HamiltonJacobi/BoundaryViscosity.lean:43`, 4 lines
- `correctorPotentialCos_neg`, `PDEBase/HamiltonJacobi/CorrectorExamples/NonuniquenessExamples.lean:51`, 7 lines
- `supersolution_add_const'`, `PDEBase/HamiltonJacobi/EffectiveHamiltonianFormulas.lean:138`, 17 lines
- `Eu`, `PDEBase/HamiltonJacobi/HomogenizationRate/DoublingSetup.lean:39`, 3 lines
- `isTerminalViscositySupersolution_mono`, `PDEBase/HamiltonJacobi/IsaacsEquation.lean:664`, 7 lines
- `neg_norm_eq_ciInf_inner_unitBall`, `PDEBase/HamiltonJacobi/IsaacsHamiltonians.lean:371`, 35 lines
- `E`, `PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas/Paths.lean:108`, 3 lines
- `timeRev_involutive`, `PDEBase/HamiltonJacobi/TerminalViscosity.lean:70`, 6 lines
- `parabolicHolderSpace_compLinearEquiv_symm`, `PDEBase/Parabolic/SchauderConstantCoefficients.lean:1123`, 7 lines
- `ckHolderSpace_compLinearEquiv_symm`, `PDEBase/Parabolic/SchauderConstantCoefficients.lean:1129`, 7 lines
