# Challenge coverage of theorem notes, 20 December 2026

On `main` at `39044cf48`, 76 notes of type `theorem` have a Lean declaration and no `challenge`, so `docs/ledger.csv` gives them formal evidence "no statement" and none reaches the book of results. This table classifies each one. A **result** is a statement a reader of the book would want, and gets a challenge. A **helper** only serves other proofs.

Summary: 39 results and 37 helpers. Every one of the 76 notes already has audit records under `reviews/`, and 35 of them are approved (19 results, 16 helpers).

## Results

| Note | Part / chapter | Lean | Review | Authors | Project lemma | Reason |
|---|---|---|---|---|---|---|
| `Brunn-Minkowski-Box-Unions` | AnalysisBase/GeometricMeasure | `AnalysisBase.GeometricMeasure.brunn_minkowski_boxUnion` | approved | claude | yes | the Brunn–Minkowski inequality for finite unions of boxes, a classical inequality in its own right; the note says nothing else uses it, so it is not a helper |
| `Maximal-Monotone-Symmetric-Is-Self-Adjoint` | AnalysisBase/Monotone | `AnalysisBase.Monotone.IsMaximalMonotoneLinear.isSelfAdjoint_of_isFormalAdjoint` | approved | antigravity |  | symmetric maximal monotone operators are self-adjoint, a textbook theorem |
| `Continuous-Time-Verification-Lower-Bound` | MFG/FiniteState | `MFG.FiniteState.verification_le_cost_of_hj_solution` | pending | antigravity | yes | verification theorem, lower bound (continuous time) |
| `Continuous-Time-Verification-Optimal-Feedback-Equality` | MFG/FiniteState | `MFG.FiniteState.verification_eq_cost_of_optimal_feedback` | pending | antigravity | yes | verification theorem, equality for the optimal feedback (continuous time) |
| `Discrete-Time-Verification-Lower-Bound` | MFG/FiniteState | `MFG.FiniteState.discrete_time_verification_le_cost` | pending | antigravity | yes | verification theorem, lower bound (discrete time); its equality form already has a challenge |
| `Kolmogorov-ProbSimplex-Invariance` | MFG/FiniteState | `MFG.FiniteState.kolmogorov_mem_probSimplex` | pending | antigravity | yes | the Kolmogorov flow keeps the probability simplex invariant |
| `Prob-Simplex-Variational-Equilibrium-Exists` | MFG/FiniteState | `MFG.FiniteState.exists_probSimplex_variational_equilibrium` | pending | antigravity |  | existence of an equilibrium for monotone finite-state MFG |
| `Prob-Simplex-Variational-Equilibrium-Exists-Unique-Strict-Mono` | MFG/FiniteState | `MFG.FiniteState.existsUnique_probSimplex_variational_equilibrium_of_strictMono` | pending | antigravity |  | existence and uniqueness of the equilibrium under strict monotonicity |
| `Classical-Cylinder-Potential-MFG-Weak-Duality` | MFG/Potential | `MFG.Potential.cylinder_primal_dual_weak_duality_c1` | approved | antigravity |  | weak duality for the time-dependent potential MFG |
| `Classical-Potential-MFG-Solution-Minimizes-Primal-and-Dual-Functionals` | MFG/Potential | `MFG.Potential.cylinder_classical_solution_minimizes_primal_and_dual` | approved | antigravity |  | optimality of classical solutions: zero duality gap |
| `Potential-Finite-State-Total-Hamiltonian-Conservation` | MFG/Potential | `MFG.Potential.totalHamiltonian_eq_initial` | pending | antigravity | yes | conservation of the total Hamiltonian along potential finite-state MFG flows |
| `Potential-Simplex-Minimizer-And-VI` | MFG/Potential | `MFG.Potential.exists_potential_minimizer_and_vi` | pending | antigravity | yes | existence of a minimizer of the potential and its first-order condition |
| `Potential-Simplex-VI-Iff-KKT-On-Support` | MFG/Potential | `MFG.Potential.potential_vi_iff_kkt_on_support` | pending | antigravity | yes | KKT characterization of the simplex variational inequality |
| `Smooth-Primal-Potential-MFG-Minimizer-Euler-Lagrange-Complementarity` | MFG/Potential | `MFG.Potential.cylinder_smooth_primal_minimizer_euler_lagrange` | approved | antigravity |  | Euler–Lagrange system of a smooth primal minimizer |
| `Stationary-Torus-Potential-MFG-Saddle-Point-Optimality` | MFG/Potential | `MFG.Potential.torus_stationary_potential_mfg_saddle_point` | pending | antigravity | yes | saddle-point optimality for the stationary potential MFG |
| `Uniform-Estimates-Split-Constant` | MFG/Weak | `MFG.Weak.PowerGrowth.uniform_estimates_split` | approved | claude |  | a priori estimate for the power-growth variational inequality |
| `Uniform-Estimates-Split-Constant-Regularizer` | MFG/Weak | `MFG.Weak.PowerGrowth.uniform_estimates_split_of_regularizer` | approved | claude |  | a priori estimate for the regularized power-growth variational inequality |
| `Mesh-AE-Unique-Cell-Interior` | NumericsBase/FiniteElements | `NumericsBase.FiniteElements.Mesh.ae_existsUnique_mem_interior_cell` | pending | antigravity |  | a mesh partitions the cube up to a null set |
| `Mesh-Cell-Intersection-Convex-Hull` | NumericsBase/FiniteElements | `NumericsBase.FiniteElements.Mesh.cell_inter_cell_eq_convexHull` | pending | antigravity |  | conformity: two cells meet in the hull of their shared vertices |
| `Mesh-Cube-Integral-Sum-Cells` | NumericsBase/FiniteElements | `NumericsBase.FiniteElements.Mesh.setIntegral_Icc_eq_sum_cell` | pending | antigravity |  | the integral over the cube is the sum over cells (Bochner) |
| `Mesh-Cube-LIntegral-Sum-Cells` | NumericsBase/FiniteElements | `NumericsBase.FiniteElements.Mesh.setLIntegral_Icc_eq_sum_cell` | pending | antigravity |  | the integral over the cube is the sum over cells (Lebesgue) |
| `Mesh-Distinct-Cells-Frontier-Intersection` | NumericsBase/FiniteElements | `NumericsBase.FiniteElements.Mesh.cell_inter_cell_eq_frontier_inter` | pending | antigravity |  | distinct cells meet only on their frontiers |
| `Mesh-Translated-Cell-Intersection-Convex-Hull` | NumericsBase/FiniteElements | `NumericsBase.FiniteElements.Mesh.cell_inter_shift_cell_eq_convexHull` | approved | antigravity |  | periodic conformity: a cell and a translate meet in the hull of shared vertices |
| `Mesh-Translated-Cells-Frontier-Intersection` | NumericsBase/FiniteElements | `NumericsBase.FiniteElements.Mesh.cell_inter_shift_cell_eq_frontier_inter` | pending | antigravity |  | a cell and a nonzero translate meet only on their frontiers |
| `Simplex-Extreme-Points` | NumericsBase/FiniteElements | `NumericsBase.FiniteElements.extremePoints_simplexHull` | pending | antigravity | yes | the extreme points of a nondegenerate simplex are its vertices, a convex-geometry result |
| `Rankine-Hugoniot-Piecewise-Constant` | PDEBase/Hyperbolic | `PDEBase.Hyperbolic.isIntegralSolution_piecewiseConst_iff` | approved | antigravity |  | the Rankine–Hugoniot condition (Evans §3.4.1) |
| `Riemann-Problem-Rarefaction-Solution` | PDEBase/Hyperbolic | `PDEBase.Hyperbolic.riemann_problem_rarefaction` | approved | antigravity |  | Evans §3.4.4 Theorem 4 (ii), without uniqueness |
| `Riemann-Problem-Shock-Solution` | PDEBase/Hyperbolic | `PDEBase.Hyperbolic.riemann_problem_shock` | approved | antigravity |  | Evans §3.4.4 Theorem 4 (i), without uniqueness |
| `Wave-Duhamel-Equation-1D` | PDEBase/Hyperbolic | `PDEBase.Hyperbolic.waveDuhamel_wave` | pending | antigravity |  | Duhamel's formula solves the nonhomogeneous wave equation |
| `Wave-Duhamel-Initial-Value-1D` | PDEBase/Hyperbolic | `PDEBase.Hyperbolic.waveDuhamel_tendsto` | pending | antigravity |  | Duhamel's formula attains its initial value |
| `Wave-Duhamel-Initial-Velocity-1D` | PDEBase/Hyperbolic | `PDEBase.Hyperbolic.waveDuhamel_tendsto_deriv` | pending | antigravity |  | Duhamel's formula attains its initial velocity |
| `Wave-Duhamel-Regularity-1D` | PDEBase/Hyperbolic | `PDEBase.Hyperbolic.waveDuhamel_contDiffOn` | approved | antigravity |  | Duhamel's formula is C² (part of Evans §2.4.2 Theorem 4) |
| `Wave-Finite-Propagation-One-Dimensional` | PDEBase/Hyperbolic | `PDEBase.Hyperbolic.wave_finite_propagation` | approved | antigravity, codex |  | finite speed of propagation (Evans §2.4.3) |
| `Wave-Half-Line-Boundary` | PDEBase/Hyperbolic | `PDEBase.Hyperbolic.waveHalfLine_boundary` | approved | antigravity |  | the reflection formula satisfies the boundary condition |
| `Wave-Half-Line-Equation` | PDEBase/Hyperbolic | `PDEBase.Hyperbolic.waveHalfLine_wave` | approved | antigravity |  | the reflection formula solves the wave equation |
| `Wave-Half-Line-Initial-Value` | PDEBase/Hyperbolic | `PDEBase.Hyperbolic.waveHalfLine_tendsto` | approved | antigravity |  | the reflection formula attains its initial value |
| `Wave-Half-Line-Initial-Velocity` | PDEBase/Hyperbolic | `PDEBase.Hyperbolic.waveHalfLine_tendsto_deriv` | approved | antigravity |  | the reflection formula attains its initial velocity |
| `Wave-Half-Line-Regularity` | PDEBase/Hyperbolic | `PDEBase.Hyperbolic.waveHalfLine_contDiffOn` | approved | antigravity |  | the reflection formula on the half-line is C² (Evans §2.4.1) |
| `Wave-Uniqueness-Interval` | PDEBase/Hyperbolic | `PDEBase.Hyperbolic.wave_unique_interval` | approved | antigravity, codex |  | uniqueness for the wave equation on an interval by energy (Evans §2.4.3) |

## Helpers

| Note | Part / chapter | Lean | Review | Authors | Project lemma | Reason |
|---|---|---|---|---|---|---|
| `Cube-Torus-AE-Equality` | AnalysisBase/Domains | `AnalysisBase.Domains.cubeToTorus_ae_eq_iff` | approved | antigravity, codex | yes | transfer lemma between `[0, 1)^d` and the torus, used by proofs that move a.e. statements across |
| `Cube-Torus-AE-Predicates` | AnalysisBase/Domains | `AnalysisBase.Domains.cubeToTorus_ae_iff` | approved | antigravity, codex | yes | transfer lemma for a.e. predicates, used by the other transfer lemmas |
| `Cube-Torus-AE-Strong-Measurability` | AnalysisBase/Domains | `AnalysisBase.Domains.cubeToTorus_aestronglyMeasurable_iff` | approved | antigravity, codex | yes | transfer lemma for measurability, a side fact of the transfer |
| `Cube-Torus-Bochner-Integral` | AnalysisBase/Domains | `AnalysisBase.Domains.cubeToTorus_integral` | approved | antigravity, codex |  | transfer lemma for integrals, used to move integral identities to the torus |
| `Cube-Torus-Composition` | AnalysisBase/Domains | `AnalysisBase.Domains.cubeToTorus_comp` | approved | antigravity, codex | yes | definitional unfolding of the transfer (`rfl`-level) |
| `Cube-Torus-Extended-Lp-Norm` | AnalysisBase/Domains | `AnalysisBase.Domains.cubeToTorus_eLpNorm` | pending | antigravity, codex | yes | transfer lemma for `eLpNorm`, a step toward the `MemLp` transfer |
| `Cube-Torus-Integrability` | AnalysisBase/Domains | `AnalysisBase.Domains.cubeToTorus_integrable_iff` | approved | antigravity, codex | yes | transfer lemma for integrability, a side fact of the transfer |
| `Cube-Torus-Lp-Membership` | AnalysisBase/Domains | `AnalysisBase.Domains.cubeToTorus_memLp_iff` | approved | antigravity, codex | yes | transfer lemma for `MemLp`, used to move Lebesgue-space hypotheses |
| `Cube-Torus-Periodic-Round-Trip` | AnalysisBase/Domains | `AnalysisBase.Domains.cubeToTorus_lift` | approved | antigravity, codex | yes | round-trip identity of the transfer, an unfolding lemma |
| `Cube-Torus-Pointwise-Product` | AnalysisBase/Domains | `AnalysisBase.Domains.cubeToTorus_mul` | approved | antigravity, codex | yes | the transfer commutes with products, an unfolding lemma |
| `Cube-Torus-Quotient-Round-Trip` | AnalysisBase/Domains | `AnalysisBase.Domains.cubeToTorus_quotient` | approved | antigravity, codex | yes | round-trip identity of the transfer, an unfolding lemma |
| `Weak-VI-On-TestSet-Of-Eventually-Eq` | AnalysisBase/Monotone | `AnalysisBase.Monotone.weak_vi_on_testSet_of_eventually_eq` | approved | claude | yes | a step of the vanishing-regularization limit (`project-lemma`), linked only from its sibling step |
| `Kolmogorov-Mass-Conservation` | MFG/FiniteState | `MFG.FiniteState.kolmogorov_sum_eq_initial` | pending | antigravity | yes | a component of the simplex invariance of the Kolmogorov flow, which is the result |
| `Kolmogorov-Positivity-Preservation` | MFG/FiniteState | `MFG.FiniteState.kolmogorov_nonneg` | pending | antigravity | yes | a component of the simplex invariance of the Kolmogorov flow, which is the result |
| `Markov-Kernel-Pushforward-Mem-ProbSimplex` | MFG/FiniteState | `MFG.FiniteState.markovKernel_pushforward_mem_probSimplex` | pending | antigravity | yes | a side fact (one step of a discrete chain stays in the simplex) |
| `Markov-Rate-Matrix-Weak-Generator-Identity` | MFG/FiniteState | `MFG.FiniteState.sum_mul_markovRateMatrix_eq_sum_stateDiff` | pending | antigravity | yes | an algebraic summation identity used in the verification proofs |
| `Prob-Simplex-Contraction-Fixed-Point-Exists-Unique` | MFG/FiniteState | `MFG.FiniteState.existsUnique_probSimplex_fixedPoint_of_contractingWith` | pending | antigravity | yes | Banach's fixed-point theorem from Mathlib applied to a closed subset; no further content |
| `ProbSimplex-Compact-And-Convex` | MFG/FiniteState | `MFG.FiniteState.isCompact_and_convex_probSimplex` | pending | antigravity | yes | a side fact about the simplex, used by the existence proofs |
| `Clipped-Hamilton-Jacobi-Source-Preserves-Half-Line-Conjugate` | MFG/Potential | `MFG.Potential.clipped_source_preserves_conjugate_and_identifies_coupling` | approved | antigravity |  | a pointwise conjugate identity used inside the duality and optimality proofs |
| `Coupling-Fenchel-Defect-and-Vacuum-Complementarity` | MFG/Potential | `MFG.Potential.coupling_fenchel_defect_nonneg_and_eq_zero_iff` | approved | antigravity |  | a pointwise Fenchel–Young defect fact used inside the duality and optimality proofs |
| `Pointwise-Hamiltonian-Flux-Defect-Vanishing-Characterization` | MFG/Potential | `MFG.Potential.hamiltonian_flux_defect_eq_zero_iff` | approved | antigravity |  | a pointwise equality case of Fenchel–Young, used inside the optimality proofs |
| `Pointwise-Hamiltonian-Flux-Fenchel-Defect-Nonnegativity` | MFG/Potential | `MFG.Potential.hamiltonian_flux_defect_nonneg` | approved | antigravity |  | a pointwise Fenchel–Young inequality, used inside the weak-duality proofs |
| `Potential-Finite-State-Total-Hamiltonian-Deriv-Zero` | MFG/Potential | `MFG.Potential.hasDerivWithinAt_totalHamiltonian_zero` | pending | antigravity | yes | the derivative step of the conservation law, which is the result |
| `Mesh-Cell-Compact` | NumericsBase/FiniteElements | `NumericsBase.FiniteElements.Mesh.isCompact_cell` | pending | antigravity |  | a side fact about cells (image of a compact simplex) |
| `Mesh-Cell-Convex` | NumericsBase/FiniteElements | `NumericsBase.FiniteElements.Mesh.convex_cell` | pending | antigravity |  | a side fact about cells (a convex hull) |
| `Mesh-Cell-Diam-Le-Size` | NumericsBase/FiniteElements | `NumericsBase.FiniteElements.Mesh.diam_le_size` | pending | antigravity |  | unfolding of the definition of the mesh size |
| `Mesh-Cell-Distance-Le-Diam` | NumericsBase/FiniteElements | `NumericsBase.FiniteElements.Mesh.euclideanNorm_sub_le_diam` | pending | antigravity |  | unfolding of the definition of the cell diameter |
| `Mesh-Cell-Frontier-Null` | NumericsBase/FiniteElements | `NumericsBase.FiniteElements.Mesh.volume_frontier_cell` | pending | antigravity |  | a step toward the a.e. cell decomposition, which is the result |
| `Mesh-Cell-Interior-Nonempty` | NumericsBase/FiniteElements | `NumericsBase.FiniteElements.Mesh.interior_cell_nonempty` | pending | antigravity |  | a side fact used for the positive-volume and frontier lemmas |
| `Mesh-Cell-Measurable` | NumericsBase/FiniteElements | `NumericsBase.FiniteElements.Mesh.measurableSet_cell` | pending | antigravity |  | a measurability side fact |
| `Mesh-Cell-Volume-Finite` | NumericsBase/FiniteElements | `NumericsBase.FiniteElements.Mesh.volume_cell_lt_top` | pending | antigravity |  | a side fact about cells |
| `Mesh-Cell-Volume-Pos` | NumericsBase/FiniteElements | `NumericsBase.FiniteElements.Mesh.volume_cell_pos` | pending | antigravity |  | a side fact about cells |
| `Mesh-One-Le-Card` | NumericsBase/FiniteElements | `NumericsBase.FiniteElements.Mesh.one_le_card` | pending | antigravity | yes | a side fact about meshes |
| `Mesh-Size-Pos` | NumericsBase/FiniteElements | `NumericsBase.FiniteElements.Mesh.size_pos` | pending | antigravity |  | a side fact about meshes |
| `Mesh-Zero-Dim-Card` | NumericsBase/FiniteElements | `NumericsBase.FiniteElements.Mesh.card_eq_one_of_zero` | pending | antigravity | yes | a degenerate-case side fact (d = 0) |
| `Mesh-Zero-Dim-Size` | NumericsBase/FiniteElements | `NumericsBase.FiniteElements.Mesh.size_eq_zero_of_zero` | pending | antigravity | yes | a degenerate-case side fact (d = 0) |
| `Flux-Derivative-Inverse-Spec` | PDEBase/Hyperbolic | `PDEBase.Hyperbolic.fluxDerivInv_spec` | approved | antigravity |  | properties of `(F')⁻¹` that the rarefaction proof uses; Evans states them in passing, not as a result |

## Outcome

**Results: 39 of 39 have a challenge that passes.** Every definition their statements need was already in `Spec/` (the module docstrings of four existing challenges said otherwise, which stopped being true when those definitions moved), so each target copies its declaration verbatim and no `Spec/` or `Interface/` file changed. `check_challenge` passes every target against the proof already on `main`. None was left out: no statement was found vacuous or misformalized.

| Branch | Chapter | Notes | Challenge files |
|---|---|---|---|
| `challenge-coverage` | PDEBase/Hyperbolic | 14 | `RiemannProblem`, `RankineHugoniot`, `WaveEnergy` (new); `WaveDuhamel`, `WaveHalfLine` (extended) |
| `challenge-coverage-mfg` | MFG/Potential, MFG/FiniteState, MFG/Weak | 15 | `Potential/ClassicalOptimality`, `Potential/FiniteState`, `FiniteState/Kolmogorov`, `FiniteState/Existence`, `Weak/PowerGrowthAprioriSplit` (new); `FiniteState/Verification` (extended) |
| `challenge-coverage-foundations` | NumericsBase/FiniteElements, AnalysisBase/GeometricMeasure, AnalysisBase/Monotone | 10 | `AnalysisBase/GeometricMeasure/BrunnMinkowski`, `AnalysisBase/Monotone/MaximalMonotoneAdjoint` (new); `NumericsBase/FiniteElements/MeshGeometry` (extended) |

A note's fingerprint does not cover its `challenge` field (`tools/project.py`, `fingerprint`), so wiring a note to its challenge leaves its audits valid: the 19 approved results stay approved.

**Audits.** No audit was queued, since none that the rules allow would change a note's state:

- 13 pending results are missing only an Anthropic audit (their authors are Google, and OpenAI has passed the current version): the three `Wave-Duhamel-*` notes other than its regularity, `Continuous-Time-Verification-Lower-Bound`, `Continuous-Time-Verification-Optimal-Feedback-Equality`, `Discrete-Time-Verification-Lower-Bound`, `Kolmogorov-ProbSimplex-Invariance`, `Prob-Simplex-Variational-Equilibrium-Exists`, `Potential-Finite-State-Total-Hamiltonian-Conservation`, `Potential-Simplex-Minimizer-And-VI`, `Potential-Simplex-VI-Iff-KKT-On-Support`, `Stationary-Torus-Potential-MFG-Saddle-Point-Optimality` and `Simplex-Extreme-Points`. Claude does not audit in this work, so they are flagged for a Claude audit.
- 7 pending results have a Codex objection to their current version: the six `Mesh-*` results other than `Mesh-Translated-Cell-Intersection-Convex-Hull`, and `Prob-Simplex-Variational-Equilibrium-Exists-Unique-Strict-Mono`. The objections are to the notes' Fidelity sections, not to the Lean: for the meshes, the fixed unit cube and periodic bundle are not disclosed as a restriction of the source's general domain; for the strict-monotone equilibrium, the source attribution fails the project-lemma rule. A new Codex audit of the unchanged notes would object again, so each needs its Fidelity section revised first, and then a Codex and a Claude audit.
- No result needs a Google audit: the three Claude-authored results are approved.

## Helpers: the owner's decision

Section 5 of `plan.md` defines a lemma page for "helpers that several proofs reach (helpers being the project's Lean declarations with no note)", so converting one of the 37 helpers would have meant deleting its note, and all 37 have audit records (16 approved). `plan.md` says nothing about that, so this work stopped and asked. **The owner decided on 20 December 2026: "Give them challenges"** (option 2 of three offered: retire the notes to lemma pages; give helpers challenges; leave them without). Every helper note and its audit records are kept, and each helper gets a challenge copied verbatim from its declaration, as the results did.

## Landing, and what waits

The first landing of `challenge-coverage-mfg` (q1036) was refused: an MFG statement needs its complete panel before it lands (section 7 of `plan.md`), and eleven of its notes lacked an Anthropic audit, among them `Discrete-Time-Verification-Equality`, whose challenge file the branch extended. The MFG work was therefore split, and q1036 cancelled. Results and helpers together:

| Branch | Notes | Results | Helpers | State |
|---|---|---|---|---|
| `challenge-coverage` | 14 | 14 | 0 | landed (q1035) |
| `challenge-coverage-foundations` | 10 | 10 | 0 | landed (q1037) |
| `challenge-helpers-foundations` | 26 | 0 | 26 | landing queued |
| `challenge-coverage-mfg-approved` | 9 | 5 | 4 | landing queued |
| `challenge-coverage-mfg-pending` | 15 | 9 | 6 | Anthropic audits recorded; two notes taken off (below); landing queued |

`challenge-coverage-mfg-pending` is cut from `challenge-coverage-mfg-approved`. It holds `Stationary-Torus-Potential-MFG-Saddle-Point-Optimality`, the three verification notes, `Kolmogorov-ProbSimplex-Invariance`, the two equilibrium notes and the three `Potential-Simplex`/`Potential-Finite-State` results, with the seven pending MFG helpers (`Potential-Finite-State-Total-Hamiltonian-Deriv-Zero`, `Kolmogorov-Mass-Conservation`, `Kolmogorov-Positivity-Preservation`, `Markov-Kernel-Pushforward-Mem-ProbSimplex`, `Markov-Rate-Matrix-Weak-Generator-Identity`, `ProbSimplex-Compact-And-Convex`, `Prob-Simplex-Contraction-Fixed-Point-Exists-Unique`). All seventeen are written by Google alone. All but two have an OpenAI pass of the current version and need only an Anthropic audit. `Prob-Simplex-Variational-Equilibrium-Exists-Unique-Strict-Mono` and `Prob-Simplex-Contraction-Fixed-Point-Exists-Unique` have a Codex objection to their current version, which concerns the note, not the Lean, and need a Fidelity revision first.

**Helpers' audits.** Of the 26 foundation helpers, 14 are pending. Ten `Mesh-*` helpers and `Cube-Torus-Extended-Lp-Norm` have a Codex objection to their current version and need a Fidelity revision; `Mesh-One-Le-Card`, `Mesh-Zero-Dim-Card` and `Mesh-Zero-Dim-Size` have an OpenAI pass and need only an Anthropic audit. No helper lacks a pass that Codex or Antigravity could now give, so no audit is queued.

## Taken off `challenge-coverage-mfg-pending`, 20 December 2026

Claude audited the fifteen other notes of the branch, and `Discrete-Time-Verification-Equality`, whose challenge file the branch extends, so that their panels are complete. Two notes still have a Codex objection to their current version and no Claude audit, so the landing rule of section 7 of `plan.md` refuses them ("still needs: panel"), and the owner asked for them to be taken off the branch so the rest can land:

| Note | Kind | Lean | Why it waits |
|---|---|---|---|
| `Prob-Simplex-Variational-Equilibrium-Exists-Unique-Strict-Mono` | result | `MFG.FiniteState.existsUnique_probSimplex_variational_equilibrium_of_strictMono` | Codex objection (fingerprint `5c69803f…`): the source attribution fails the project-lemma rule |
| `Prob-Simplex-Contraction-Fixed-Point-Exists-Unique` | helper | `MFG.FiniteState.existsUnique_probSimplex_fixedPoint_of_contractingWith` | Codex objection (fingerprint `07af2a14…`) to its Fidelity section |

Taken off, in one commit and no history rewritten: the two targets of `Challenges/MFG/FiniteState/Existence.lean` and their names in `Challenges/MFG/FiniteState/Existence.json`, and the `challenge: "Challenges.MFG.FiniteState.Existence"` line of each note (the notes are back as they are on `main`). The module docstring of the challenge now names only the remaining target. Neither note's Lean or proof changes.

To put them back once each Fidelity section is revised and has a Codex pass and a Claude audit of the new version: add the line `challenge: "Challenges.MFG.FiniteState.Existence"` to each note's front matter after its `lean:` line, add both names to `theorem_names` in `Existence.json`, and restore these two targets, as removed, before `end MFG.FiniteState` in `Existence.lean` (restoring the docstring's mention of contractions and of uniqueness under strict monotonicity):

```lean
/-- Existence and uniqueness of a variational equilibrium on `ProbSimplex ι` for a continuous
strictly Lasry–Lions monotone operator `A : (ι → ℝ) → (ι → ℝ)`.

Source: finite-state strict monotonicity specialization of Ferreira, Gomes, and Üçer (2025), §2.4,
Theorem 2.16 and Remark 2.17, printed pp. 11–12. -/
theorem existsUnique_probSimplex_variational_equilibrium_of_strictMono
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : (ι → ℝ) → (ι → ℝ)}
    (hCont : ContinuousOn A (ProbSimplex ι))
    (hStrictMono : IsStrictlyLasryLionsMonotoneOn (ProbSimplex ι) A) :
    ∃! m_star, m_star ∈ ProbSimplex ι ∧
      ∀ ν ∈ ProbSimplex ι, 0 ≤ ∑ i, A m_star i * (ν i - m_star i) := by
  sorry

/-- Existence and uniqueness of a fixed-point equilibrium on `ProbSimplex ι` for a contractive
best-response / forward-backward map `Φ : (ι → ℝ) → (ι → ℝ)` with Lipschitz constant `K < 1`.

Source: contractive fixed-point regime of Gomes, Mohr, and Souza (2010), §2.1, Theorem 1, pp.
312–313; finite-state counterpart of the Banach contraction argument in Gomes, Pimentel, and
Voskanyan (2016), Chapter 10, §10.1, printed pp. 92–94. -/
theorem existsUnique_probSimplex_fixedPoint_of_contractingWith
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {Φ : (ι → ℝ) → (ι → ℝ)} {K : NNReal}
    (hMap : MapsTo Φ (ProbSimplex ι) (ProbSimplex ι))
    (hK : K < 1)
    (hLip : ∀ m₁ ∈ ProbSimplex ι, ∀ m₂ ∈ ProbSimplex ι,
      dist (Φ m₁) (Φ m₂) ≤ K * dist m₁ m₂) :
    ∃! m_star, m_star ∈ ProbSimplex ι ∧ Φ m_star = m_star := by
  sorry
```
