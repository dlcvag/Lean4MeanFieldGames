# Gomes–Üçer: packets for existence of VI-solutions

Date: 20 November 2026. Task: `GU-VI-EXISTENCE-PACKETS`.
Source inspection at `7716aef16dcb2a45f5f508f7109d8c14bf8042a8`, the local `main`
and the starting commit of `work/GU-VI-EXISTENCE-PACKETS`.

The reusable early analysis is largely present. The paper operator, its estimates,
and its existence proof are not: the paper's production directory contains only
`Spec/Definitions.lean`. The largest remaining library work is the periodic-cylinder
BV trace and limit interface. Euclidean BV representation and box compactness now exist;
they should not be scheduled again as new theorems.

This is a source-based work decomposition, not a proof, build result, statement approval,
or fidelity audit. “Existing” below means that the named declaration and its proof body
were read in this checkout; compilation, challenge checking, and review currency were
not established. No Lean commands were run. All packet contracts are **proposals in words,
not compiled Lean signatures**. Packet IDs are local planning IDs, not dispatched tasks.

## 1. Source and exact target

The authoritative paper is arXiv:2606.28378v1, recorded in
[`GomesUcer2026.toml`](../paper_registry/GomesUcer2026.toml), with existing bibliography key
`gomesExistenceStructureFirstOrder2026`. The inspected
[`main.tex`](<literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex>)
has 3,866 lines and SHA-256
`22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f`, matching the registry.
All paper line numbers here refer to that file, not the older Overleaf snapshot.

The target is `TimeDependentMFGChallenge.Theorems.weak_exists` in
[`MainTheorems.lean`](../examples/GomesUcer2026/Challenges/Papers/GomesUcer2026/MainTheorems.lean),
lines 435–446. The corresponding definitions are copied into
[`Spec/Definitions.lean`](../examples/GomesUcer2026/lean/Papers/GomesUcer2026/Spec/Definitions.lean).
The target currently has `sorry`; no solution theorem was found.

Its inputs are positive dimension, Problem 1 data, Assumptions 1 and 2, and **7A or 7B**.
Set β′ = β/(β−1) and γ = αβ′, with α, β > 1. Its witnesses are m, u, the spatial gradient
Du, the signed time derivative ν, and the actual interior traces u0 and uEnd. It concludes:

- `TimeDependentMFGChallenge.IsVISolution`, including the full measure-valued inequality;
- `TimeDependentMFGChallenge.SolutionRegularity`: m in Lβ, Du in Lα, nonnegative singular
  time derivative and its negative density in Lβ′, and the shifted energy bound for **every**
  shift with one common constant and genuine integrability;
- for those **same witnesses**, Assumption 3 implies
  `TimeDependentMFGChallenge.HJUpperIntegrability`.

The proof follows Section 3, ending at line 2140. Its preliminary inputs are `rmk:cxty`,
`res:H.upper.simple`, `dphdotp-minus-h.lower.bound`, and `thm:monotone.abstract-weak`.
The graph and plans were read as dependency evidence:
[`GomesUcer2026-graph.md`](../paper_registry/analysis/GomesUcer2026-graph.md),
[`GU_EARLY_PLAN.md`](GU_EARLY_PLAN.md), [`GU_STAGE4_PLAN.md`](GU_STAGE4_PLAN.md), and
[`BV_PLAN.md`](BV_PLAN.md). Their old line numbers and missing-work claims are not current.
Their admitted planning blocks are not production proofs, even where the documents report
that those blocks elaborated in an earlier task.

## 2. Existing declarations to reuse

R-identifiers name evidence groups for the packet tables. Every declaration below is given
with its full name and repository file. The tables distinguish reusable ingredients from
the still-missing paper application.

### R1–R5: domain, Sobolev space and variational inequalities

| ID | Existing declarations | File and actual coverage |
|---|---|---|
| R1 | `AnalysisBase.Sobolev.Cylinder.cylinderMeasure`, `AnalysisBase.Sobolev.Cylinder.C1PeriodicTest`, `AnalysisBase.Sobolev.Cylinder.HasWeakTimeDeriv`, `AnalysisBase.Sobolev.Cylinder.HasWeakSpaceDeriv`, `AnalysisBase.Sobolev.Cylinder.SobolevGraph` | `lean/AnalysisBase/Spec/Sobolev/Cylinder.lean`: native time × quotient torus, weak graph. `lean/AnalysisBase/Sobolev/Cylinder.lean` supplies its closed-graph/completeness infrastructure and `AnalysisBase.Sobolev.Cylinder.terminalWeakGraph`. Check the instance surface when assembling the product; these are not the raw-coordinate challenge definitions. |
| R1 | `AnalysisBase.Sobolev.Cylinder.weakGraph_isClosed`, `AnalysisBase.Sobolev.Cylinder.sobolevGraph_reflexive`, `AnalysisBase.Sobolev.Cylinder.terminalWeakGraph_isClosed`, `AnalysisBase.Sobolev.Cylinder.terminalWeakGraph_reflexive` | `lean/AnalysisBase/Sobolev/Cylinder.lean`: the closedness and reflexivity facts needed for X. |
| R1 | `AnalysisBase.Sobolev.CylinderGreen.c1SobolevGraph` | `lean/AnalysisBase/Sobolev/CylinderGreen.lean`: puts C1 periodic lifts into the weak graph. |
| R1 | `AnalysisBase.Sobolev.Cylinder.cylinderMeasure_univ`, `AnalysisBase.Sobolev.Cylinder.cylinder_fubini`, `AnalysisBase.Sobolev.Cylinder.cylinder_isSeparable` | `lean/AnalysisBase/Sobolev/Cylinder.lean`: finite cylinder mass, integrable Fubini and separable measure for scalar Lp extraction. |
| R2 | `AnalysisBase.Sobolev.CylinderTraceTheorem.sliceTrace`, `AnalysisBase.Sobolev.CylinderTraceTheorem.initialTrace`, `AnalysisBase.Sobolev.CylinderTraceTheorem.terminalTrace`, `AnalysisBase.Sobolev.CylinderTraceTheorem.sliceTrace_c1`, `AnalysisBase.Sobolev.CylinderTraceTheorem.ker_terminalTrace`, `AnalysisBase.Sobolev.CylinderTraceTheorem.mem_terminalWeakGraph_iff_terminalTrace_eq_zero`, `AnalysisBase.Sobolev.CylinderTraceTheorem.isClosed_terminalDataAffineSubspace` | `lean/AnalysisBase/Sobolev/CylinderTraceTheorem.lean`: bounded all-time traces, agreement with C1 lifts, closed affine terminal condition. The kernel lives in the Sobolev graph; `terminalWeakGraph` lives in the ambient jet, so use the proved identification, not literal equality of differently typed subspaces. |
| R3 | `AnalysisBase.Sobolev.CylinderRepresentative.HasWeakTimeDeriv.ae_eq_canonicalRep`, `AnalysisBase.Sobolev.CylinderRepresentative.HasWeakTimeDeriv.integral_add_timeDeriv_eq_boundary` | `lean/AnalysisBase/Sobolev/CylinderRepresentative.lean`: absolutely continuous representatives for **integrable time densities**. |
| R3 | `AnalysisBase.Sobolev.CylinderTraceTheorem.sobolev_time_green`, `AnalysisBase.Sobolev.CylinderTraceTheorem.norm_value_le_of_mem_terminalWeakGraph`, `AnalysisBase.Sobolev.CylinderTraceTheorem.sliceTrace_sub_eq_toLp_intervalSlice` | `lean/AnalysisBase/Sobolev/CylinderTraceTheorem.lean`: Sobolev Green, terminal-zero Poincaré and the slice FTC identity. None is BV Green for a singular time derivative. |
| R4 | `AnalysisBase.Sobolev.negative_part_sobolev`, `AnalysisBase.Sobolev.sliceTrace_comp_continuous` | `lean/AnalysisBase/Sobolev/CylinderLattice.lean`: negative-part spatial/time derivatives and compatibility with **every** slice trace already exist. Old stage-4 L3 is no longer missing. |
| R5 | `AnalysisBase.Monotone.IsMonotoneOperator`, `AnalysisBase.Monotone.IsCoerciveOperator`, `AnalysisBase.Monotone.IsHemicontinuousOperator` | `lean/AnalysisBase/Spec/Monotone/Basic.lean`: operator predicates. |
| R5 | `AnalysisBase.Monotone.exists_weak_vi`, `AnalysisBase.Monotone.strong_vi_of_weak_vi`, `AnalysisBase.Monotone.exists_strong_vi` | `lean/AnalysisBase/Monotone/VariationalInequality.lean`: the abstract theorem used at `thm:monotone.abstract-weak`; weak existence returns a point in the closure, strong existence uses closedness and hemicontinuity. |
| R5 | `AnalysisBase.Monotone.exists_strong_vi_affine`, `AnalysisBase.Monotone.isCoerciveOperator_of_rpow_lower_bound` | `lean/AnalysisBase/Monotone/AffineVariationalInequality.lean`: affine-coordinate adapter and eventual power lower bound; early V1–V2 exist. |
| R5 | `AnalysisBase.Monotone.isCoerciveOperator_of_product_power_lower_bound`, `AnalysisBase.Monotone.absorb_lower_power` | `lean/AnalysisBase/Monotone/CoerciveCriteria.lean`: distinct component powers and lower-order absorption. The GU energy lower bound must still be proved. |

### R6–R11: nonlinear coefficients, duality, compactness and current MFG work

| ID | Existing declarations | File and actual coverage |
|---|---|---|
| R6 | `AnalysisBase.Lp.aestronglyMeasurable_sections_nonnegative_density`, `AnalysisBase.Lp.aestronglyMeasurable_gradient_sections`, `AnalysisBase.Lp.aestronglyMeasurable_nemytskii_euclidean` | `lean/AnalysisBase/Lp/CaratheodoryComposition.lean`: early M1–M3, including density zero and genuine gradient evidence. Challenge `HasFDerivAt`/coordinate derivatives need an adapter. |
| R6 | `AnalysisBase.Lp.memLp_nemytskii_mixed_nonneg_vec`, `AnalysisBase.Lp.tendsto_nemytskii_mixed_nonneg_vec` | `lean/AnalysisBase/Lp/NemytskiiMixed.lean`: vector compositions for nonnegative density with explicit growth hypotheses; not a source of Hamiltonian growth bounds. |
| R7 | `AnalysisBase.Lp.memLp_of_mfg_hamiltonian_growth`, `AnalysisBase.Lp.memLp_smul_of_mfg_drift_growth`, `AnalysisBase.Lp.integrable_mfg_segment_majorant` | `lean/AnalysisBase/Lp/GrowthExponents.lean`: early L1–L3; H in Lβ′, mDpH in Lγ′, and an integrable segment majorant once measurability and pointwise bounds are supplied. |
| R8 | `AnalysisBase.Convex.norm_norm_rpow_smul`, `AnalysisBase.Convex.continuous_norm_rpow_smul`, `AnalysisBase.Convex.inner_norm_rpow_smul_sub_nonneg`, `AnalysisBase.Convex.inner_norm_rpow_smul_sub_lower_bound` | `lean/AnalysisBase/Convex/GammaPower.lean`: early P1–P4 for γ > 1, including 1 < γ < 2 and the continuous combined power map at zero. |
| R8 | `AnalysisBase.Monotone.rpow_sub_two_mul_sub_eq_zero_iff`, `AnalysisBase.Monotone.rpow_sub_two_mul_strictMono`, `AnalysisBase.Monotone.continuous_rpow_sub_two_mul` | `lean/AnalysisBase/Monotone/PowerMap.lean`: scalar rigidity and continuity for the branch-A barrier. |
| R9 | `AnalysisBase.Lp.norm_inner_lpPairing_le` | `lean/AnalysisBase/Lp/VectorPairing.lean`: vector dual pairing bound, early B1. |
| R9 | `AnalysisBase.Lp.norm_lpPairing_le` | `lean/AnalysisBase/Lp/DualityL1.lean`: public scalar pairing bound. The similarly named lemma in `Duality.lean` is private. |
| R9 | `AnalysisBase.Sobolev.existsUnique_cylinder_coefficient_functional`, `AnalysisBase.Sobolev.norm_cylinder_coefficient_functional_le` | `lean/AnalysisBase/Sobolev/CylinderDual.lean`: genuine continuous dual element, with **minus** the initial trace pairing. Requires coefficients in the conjugate spaces; restriction to the terminal kernel remains an application. |
| R10 | `AnalysisBase.Lp.convex_nonnegCone`, `AnalysisBase.Lp.isClosed_nonnegCone`, `AnalysisBase.Lp.ae_nonneg_of_weakly_tendsto`, `AnalysisBase.Lp.tendsto_integral_mul_of_weakly_tendsto` | `lean/AnalysisBase/Lp/NonnegCone.lean`: cone geometry, weak preservation of sign and fixed-test weak pairings. |
| R10 | `AnalysisBase.Lp.reflexive_lp`, `AnalysisBase.Lp.exists_subseq_weakly_tendsto_lp` | `lean/AnalysisBase/Lp/Reflexive.lean`: real scalar finite-measure Lp for 1 < p < ∞; this subsequence theorem additionally uses a separable measure. |
| R10 | `AnalysisBase.FunctionalAnalysis.reflexive_prod`, `AnalysisBase.FunctionalAnalysis.reflexive_pi`, `AnalysisBase.FunctionalAnalysis.reflexive_of_isClosed` | `lean/AnalysisBase/FunctionalAnalysis/Reflexive.lean`: product and closed-subspace assembly. |
| R10 | `AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive` | `lean/AnalysisBase/FunctionalAnalysis/ReflexiveGeneral.lean`: general reflexive extraction without a separability hypothesis. |
| R10 | `AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_prod`, `AnalysisBase.FunctionalAnalysis.weakly_tendsto_prod_iff`, `AnalysisBase.FunctionalAnalysis.weakly_tendsto_pi_iff` | `lean/AnalysisBase/FunctionalAnalysis/WeakProduct.lean`: common finite-product limits, usable for vector coordinates. |
| R11 | `MFG.Uniqueness.lasryLions_antitone_in_m`, `MFG.Uniqueness.lasryLions_dpH_monotone_in_p` | `lean/MFG/Uniqueness/LasryLionsMonotone.lean`: pointwise algebra for **strictly positive** density. Does not prove the zero-density convexity and full growth conclusions required here. |

Current MFG modules are not empty, contrary to the historical summary in `AGENTS.md`.
However, `MFG.TimeDependentExistence.valueFunction_lower_bound` and
`MFG.TimeDependentExistence.timeDependent_first_order_energy_bound`
(`lean/MFG/TimeDependentExistence/FirstOrderEnergy.lean`) treat smooth classical quadratic
systems. `MFG.Weak.porretta_polynomial_cross_estimate`
(`lean/MFG/Weak/CrossEstimates.lean`) treats a smooth viscous quadratic setting.
None supplies `prop:uinitial.and.m.bound`, the GU barrier, or `cross-estimate`.
The stationary paper's growth proofs are adaptation evidence only: no cross-paper imports.
No current reusable proof of the three GU Hamiltonian consequences was found.

### R12–R16: BV, signed measures and limit calculus

| ID | Existing declarations | File and actual coverage |
|---|---|---|
| R12 | `AnalysisBase.BoundedVariation.MemBV`, `AnalysisBase.BoundedVariation.HasBVGradient` | `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`: Euclidean variation and finite vector derivative, not periodic-cylinder BV. |
| R12 | `AnalysisBase.BoundedVariation.memBV_iff_gradient`, `AnalysisBase.BoundedVariation.gradient_unique_mass` | `lean/AnalysisBase/BoundedVariation/DerivativeInterface.lean`: Euclidean derivative representation, uniqueness and mass identity. |
| R12 | `AnalysisBase.BoundedVariation.variation_lowerSemicontinuous` | `lean/AnalysisBase/BoundedVariation/VariationDensity.lean`: local L1 convergence and a locally integrable limit give variation lower semicontinuity. |
| R12 | `AnalysisBase.BoundedVariation.bv_local_compactness`, `AnalysisBase.BoundedVariation.bv_box_compactness` | `lean/AnalysisBase/BoundedVariation/BoxCompactness.lean`: local and global-on-box strong L1 compactness from full BV bounds. No periodic seam identification, traces, or spatial absolute continuity is supplied. |
| R13 | `AnalysisBase.BoundedVariation.exists_signed_disintegration` | `lean/AnalysisBase/BoundedVariation/SignedDisintegration.lean`: reconstruction and exact integrated variation; assumes the variation's spatial marginal is absolutely continuous. Deriving that hypothesis from a time derivative relation and identifying BV slices remain work. |
| R13 | `AnalysisBase.BoundedVariation.signedMeasure_decomposition`, `AnalysisBase.BoundedVariation.signedMeasure_decomposition_unique`, `AnalysisBase.BoundedVariation.signedMeasure_decomposition_null`, `AnalysisBase.BoundedVariation.HasBVGradient.coord_decomposition` | `lean/AnalysisBase/BoundedVariation/DerivativeInterface.lean`: density/singular decomposition and support bookkeeping, useful for the challenge's ambient-volume convention. |
| R14 | `AnalysisBase.BoundedVariation.rectangle_bv_derivatives_of_weakDeriv`, `AnalysisBase.BoundedVariation.rectangle_bv_derivatives_tendsto`, `AnalysisBase.BoundedVariation.rectangle_bv_deriv_x_add_density_nonneg_of_tendsto` | `lean/AnalysisBase/BoundedVariation/RectangleDerivative.lean`: planar rectangle derivative densities, bounded-variation interior-test limits, and positivity with a **fixed** density. Arbitrary dimension, periodicity and weakly varying Lp densities need further proofs. |
| R14 | `AnalysisBase.Sobolev.Torus.hasWeakDeriv_cubeToTorus_iff`, `AnalysisBase.Sobolev.Torus.exists_w1p_of_cube`, `AnalysisBase.Sobolev.Torus.exists_periodic_cube_representatives` | `lean/AnalysisBase/Sobolev/TorusCube.lean`: spatial Sobolev cube/torus bridges; not the cylinder BV measure-and-trace bridge. |
| R14 | `AnalysisBase.Domains.cubeToTorus_eLpNorm`, `AnalysisBase.Domains.cubeToTorus_memLp_iff`, `AnalysisBase.Domains.cubeToTorus_integrable_iff`, `AnalysisBase.Domains.cubeToTorus_integral`, `AnalysisBase.Domains.cubeToTorus_ae_eq_iff` | `lean/AnalysisBase/Domains/CubeTorus.lean`: spatial raw half-open cube/Haar bridges already exist for arbitrary representatives. Their product-time and signed-measure applications are distinct work. |
| R14 | `AnalysisBase.Domains.cellEquiv_measurePreserving`, `AnalysisBase.Domains.toLp_cell_measurePreserving`, `AnalysisBase.Domains.integral_lift`, `AnalysisBase.Domains.torusTranslate_isometry` | `lean/AnalysisBase/Domains/TorusModel.lean`: measure and Euclidean-cell conversions and Lp translation support. |
| R14 | `AnalysisBase.Domains.exists_normalized_cellKernel`, `AnalysisBase.Domains.torusAverage_tendsto` | `lean/AnalysisBase/Domains/TorusSmoothing.lean`: periodic kernels and finite-exponent Lp approximation. The latter alone is not the closed-cylinder uniform approximation required by Q43. |
| R15 | `AnalysisBase.FunctionalAnalysis.signed_riesz_representation`, `AnalysisBase.FunctionalAnalysis.signed_riesz_norm` | `lean/AnalysisBase/FunctionalAnalysis/SignedRiesz.lean`: signed representation on compact metric spaces and total variation = functional norm. Endpoint-measure sequential compactness still needs assembly. |
| R15 | `AnalysisBase.FunctionalAnalysis.metrizableSpace_weakDual_closedBall_iff_separableSpace` | `lean/AnalysisBase/FunctionalAnalysis/Separability.lean`: weak-star metrizability support for that assembly. Compactness and separability of the continuous-test space must be instantiated. |
| R16 | `AnalysisBase.Monotone.weak_vi_of_strong_vi` | `lean/AnalysisBase/Monotone/VanishingRegularization.lean`: finite-ε Minty algebra. |
| R16 | `AnalysisBase.FunctionalAnalysis.le_liminf_of_weakly_tendsto_of_convexOn` | `lean/AnalysisBase/FunctionalAnalysis/WeakClosure.lean`: convex lower semicontinuous EReal-valued functional gives weak sequential lower semicontinuity. The bounded-weight power functional still needs its hypotheses proved. |
| R16 | `AnalysisBase.FunctionalAnalysis.norm_le_liminf_of_weakly_tendsto`, `AnalysisBase.FunctionalAnalysis.tendsto_apply_of_weakly_tendsto_of_tendsto` | `lean/AnalysisBase/FunctionalAnalysis/WeakConvergence.lean`: norm bounds and weak/strong pairing calculus. |

Two tempting shortcuts do not meet the available hypotheses:

- `AnalysisBase.Monotone.exists_weak_vi_of_regularized_strong_vi`, in
  `lean/AnalysisBase/Monotone/VanishingRegularization.lean`, requires a uniformly bounded
  sequence in one reflexive space. GU has only ε-weighted W1,γ bounds and obtains a BV
  limit with a possible terminal defect. Its abstract limit cannot be substituted here.
- `AnalysisBase.BoundedVariation.strict_convergence_weak_derivatives`, in
  `lean/AnalysisBase/BoundedVariation/WeakApproximation.lean`, requires convergence of
  variation masses, which the paper does not prove. Use bounded-variation distributional
  passage and continuous-test approximation, extending the R14 idea instead.

## 3. Packet conventions and order

The tables follow the paper's proof order, inserting a library prerequisite immediately
before its first use. Independent library prerequisites can be developed earlier in
parallel. `L` means reusable work in `lean/`; `P` means work in the paper package under
`examples/GomesUcer2026/lean/Papers/GomesUcer2026/`. Paths are proposed destinations,
not edits authorized by this documentation task. Use existing permitted interfaces, and
log any future Spec/interface change under the project's normal rules. Do not change the
challenge to fit an implementation.

Each row is a separate packet with a **target total of at most 500 Lean lines**, including
local support lemmas. Estimates are planning bounds, not measured proof lengths. The
BV rows are the least certain; their independent obligations are split into lettered
packets below. If implementation reveals further work beyond a ceiling, it needs another
packet. A reference such as Q26 means all its lettered packets; partial dependencies use
the suffix explicitly. No row delegates
an entire BV theory, Section 3, or an unproved compactness assumption as one proof.
Existing R-items are prerequisites, not requests to re-prove them.

### A. Preliminary Hamiltonian facts and regularized existence

Paper order: `rmk:cxty` (553–558), the two growth consequences (624–632),
`thm:monotone.abstract-weak` (1166), then Section 3.1 (1445–1550).

| Packet / title | Paper label; statement in words and missing work | Dependencies / available step | Placement; lines |
|---|---|---|---|
| Q01a — Product-cell and momentum transport | `prob.mfg`, `eq:alpha.beta`: expose product measure/cell integration and finite-dimensional norm/pairing conversions for the time × torus setting. Preserve unnormalized time measure and normalized spatial measure. | R1, R14 and existing domain measure equivalences; add only missing product adapters. | L, `AnalysisBase/Domains/CylinderCell.lean`; 250–450. |
| Q01b — Periodic smooth-test transport | `prob.mfg`, `defA`: transport raw periodic C1 tests and genuine derivatives to the library cylinder, with coordinate gradient/dot pairing identities and endpoint agreement. | Q01a, R1–R3, R14; generic tests, no paper imports. | L, `AnalysisBase/Sobolev/CylinderCellTests.lean`; 250–450. |
| Q01c — Exact challenge data instantiation | `prob.mfg`, `eq:alpha.beta`: instantiate the model with the challenge data and exponents. Construct a periodic representative of the genuine gradient and prove it agrees with supplied DpH a.e. on the challenge cell; derive the needed measurability. DpH outside that cell is unconstrained. | Q01a–Q01b, R6; challenge definitions. Final BV witness transport is Q50–Q51. | P, `ModelBridge.lean`; 250–450. |
| Q02 — Monotonicity at density zero and convexity | `rmk:cxty`: H is antitone in m ≥ 0 and convex in p for each m ≥ 0; pass positive-density gradient monotonicity to m = 0 by continuity and derive the tangent inequality. | R11 positive-density algebra; generic library-native derivative, continuity and monotonicity hypotheses. Q01c supplies the paper instantiation, not an import dependency. | L, `MFG/Systems/HamiltonianMonotonicity.lean`; 250–450. |
| Q03 — Hamiltonian upper growth | `res:H.upper.simple`: derive H(p,m) ≤ C₁(|p|^α + V) − m^(β−1)/C₁ from the zero-momentum bound and DpH growth, by the cited FTC/Young argument. Constants depend only on structural data, not z,p,m. | Generic pointwise derivative/growth hypotheses; independent of paper Q01c. R6–R7 compose the resulting estimate but do not prove it. | L, `MFG/Systems/HamiltonianGrowth.lean`; 300–500. |
| Q04 — Lagrangian coercive growth | `dphdotp-minus-h.lower.bound`: derive DpH·p − H ≥ c(|p|^α + m^(β−1)) − C₁V, including m = 0, following the paper's cited convexity/growth argument. | Q02–Q03, Assumption 2. No currently matching full theorem. | L, `MFG/Systems/HamiltonianLagrangian.lean`; 300–500. |
| Q05 — The affine admissible set | Unlabelled definitions at 1447–1457: X = Lβ × W1,γ with zero terminal trace is reflexive, and K = nonnegative densities × (uT + that kernel) is nonempty, closed and convex. Construct the C1 lift of uT and center the coordinates at (0,uT). | Q01; R1–R3, R5, R10 already give the ingredients. | P, `Admissible.lean`; 200–350. |
| Q06 — GU coefficient integrability | `defA`, first paragraph of the following proposition: compose H,DpH with admissible pairs, prove H ∈ Lβ′ and mDpH ∈ Lγ′, and every bulk/boundary pairing is finite. | Q01, Q03, Q05; R6–R7, R9. γ > β′; no assumption γ ≥ 2. | P, `OperatorIntegrability.lean`; 250–450. |
| Q07 — A as a bounded dual element | `defA`: define the operator with the exact four terms and initial minus sign, restrict the R9 functional to X, and prove its integral evaluation formula. Extend off K only as required by the total-function abstract API. | Q05–Q06; R9. | P, `Operator.lean`; 200–350. |
| Q08 — Monotonicity and hemicontinuity of A | Unlabelled proposition at 1466–1496: cancel the two time terms and the fixed boundary functional; apply `hmon`. For segments in K use the fixed majorant and dominated convergence, keeping continuity a.e. in z. | Q02, Q06–Q07; R7 supplies the majorant. | P, `OperatorProperties.lean`; 250–450. |
| Q09 — The space-time power regularizer | `defAepsi`: add both γ-power terms, prove they define bounded dual elements, are monotone and hemicontinuous for all γ > 1. | Q05–Q08; R8–R9. The nonlinear power map is already proved. | P, `Regularization.lean`; 200–350. |
| Q10 — The coercive test calculation | `eq:coercive-test.Aepsi`, `eq:coercive.Aepsi`: expand against (m,u−uT), subtract the operator at (0,uT), and prove the density plus ε-weighted derivative lower bound by Q04 and Young absorption. | Q04, Q06–Q09; R8. ε is fixed and positive here; constants may depend on it. | P, `CoerciveEstimate.lean`; 350–500. |
| Q11 — Regularized strong VI existence | `prop:regularized-solutions`: use terminal-zero Poincaré to turn Q10 into norm coercivity, then apply the affine strong VI theorem. Return an admissible pair for every ε > 0, with no assumptions 7A/7B. | Q05, Q08–Q10; R3, R5. | P, `RegularizedExistence.lean`; 200–350. |

Q02–Q04 are reusable mathematics even though their first consumer is this paper. The paper
cites the stationary growth arguments; reusing those proofs must promote/adapt the needed
mathematics into the library, with no import of another paper. Internal norm-equivalence
constants do not authorize changing `HypothesisPowerGrowth` or its shared C,V parameters.

### B. Regularized equations and six basic bounds

Paper order: `lem:strong-epsi` (1551–1595), then
`prop:uinitial.and.m.bound` (1600–1703), including its three proof steps.

| Packet / title | Paper label; statement in words and missing work | Dependencies / available step | Placement; lines |
|---|---|---|---|
| Q12 — HJ inequality and complementarity | `hjb-strong-epsi`: density tests m+φ give u_t−H ≥ 0; tests m(1±φ) give m(u_t−H)=0, hence equality where m>0. Establish test admissibility and integrability first. | Q06–Q11; R10 cone and pairing facts. | P, `RegularizedHJ.lean`; 250–400. |
| Q13 — Regularized transport | `transport-strong-epsi`: value variations u±φ give the equality for every terminal-zero W1,γ test, including the initial trace term and both ε terms. | Q06–Q11; R2–R3. Together with Q12 proves `lem:strong-epsi`. | P, `RegularizedTransport.lean`; 150–250. |
| Q14 — Energy identity | Step 1, `hjb-times-m`, `transport-against-u`, `basic-equality`: test transport by u−uT and use complementarity to replace m u_t by mH. | Q12–Q13; Q06 guarantees the integrals are finite. | P, `BasicEnergy.lean`; 200–350. |
| Q15 — Absorbed energy inequality | `first-estimate-crude`, `first-estimate`: control all lower-order terms, retaining the weighted negative initial trace on the left and positive initial trace on the right. | Q03–Q04, Q14; R5 absorption and Hölder/Young. | P, `BasicEnergyAbsorption.lean`; 300–450. |
| Q16 — Negative time part and upper slices | Step 2, `hjb-estimated-wo-Du`, `ut-minus-bound.in-terms-of-m`, `pre-sesqui-estimate.for-remark-reference`, `sesqui-estimate`, `second-estimate`: integrate the HJ lower bound along the canonical time representative, then apply Hölder/Fubini to control every slice's positive part in Lβ′ by ∫m^β+1. | Q12–Q13; R2–R3. Use a common a.e. representative for the paper's pointwise slice argument. | P, `UpperSliceEstimates.lean`; 300–500. |
| Q17 — Close all six uniform estimates | Step 3 of `prop:uinitial.and.m.bound`: combine Q15 with Q16 at s=0 and absorb the sublinear power. Obtain `u.initial.m0`, `mDu-basic`, `m.bound`, `epsi-dependent-bound`, `ut-minus-bound`, `u.upper.beta'-uniform-in-time`. | Q15–Q16. Quantify one constant before ε and the solution, for 0 < ε ≤ 1. | P, `BasicUniformEstimates.lean`; 150–300. |

### C. The two lower-bound branches, derivative bounds and cross estimate

Paper order: `prop:uepsi-lower-bound-A` (1709–1805),
`prop:uepsi-lower-bound-B` (1823–1841), `prop:uinitial.lower` (1845–1854),
`prop:Du.bound` (1860–1885), shift construction (1887–1896), then
`cross-estimate` (1898–1946).

| Packet / title | Paper label; statement in words and missing work | Dependencies / available step | Placement; lines |
|---|---|---|---|
| Q18 — Negative-part barrier test | Branch A, `transport-epsi-on.one.side`, `transport-epsi-one.side-applied.at.u`: make φ = u+c(T−t)+‖uT‖∞ and φ⁻ valid tests, obtain the one-sided transport identity and initial boundary term. | Q13; R4 already proves the negative-part derivatives and every trace formula. Require 7A only in this branch. | P, `LowerBarrierTest.lean`; 200–350. |
| Q19 — Barrier sign and rigidity | `remove-u-epsi-by-increasing-function-trick-blue`, `transport-one-side-applied-and-cleaned`, `eq:lower-bound-w`: show L≤0≤B≤L, recover equality in the discarded power-map term, prove φ⁻ and all its traces vanish, and obtain the uniform negative-part L∞ bound. | Q02, Q12, Q18; R8 scalar strict monotonicity, R2–R4. No division by the density. | P, `LowerBoundA.lean`; 300–500. |
| Q20 — Positive-density branch and disjunction | `prop:uepsi-lower-bound-B`, `u-lower-L1-uniform-in-time`, `prop:uinitial.lower`: under 7B use the positive minimum of continuous m0 and the initial weighted bound, then the temporal HJ estimate. Combine with Q19 by cases to get the common all-slice L1 negative bound. | Q16–Q17 for branch B; Q19 only for branch A. **7A or 7B**, never both. | P, `LowerBoundB.lean`; 200–350. |
| Q21 — Positive time part and spatial gradient | `prop:Du.bound`, `ut-plus-bound`, `Du.bound`: integrate u_t using terminal and initial traces, bound its positive part by the negative part and initial negative trace, then integrate `Du-alpha-upper-bound:hjb+Hlower`. | Q12, Q17, Q20; R3 Green. | P, `DerivativeEstimates.lean`; 200–350. |
| Q22 — Cylinder shifts and truncated intervals | Unlabelled shift definition before `cross-estimate`: translate space by Haar invariance and time by s, on (0,T−s); prove integral change-of-variables, Lp bounds, weak-continuity of fixed shifts and restrictions, including s=T. | R1, R14, native translation/measure APIs. No Hamiltonian regularity in z is used. | L, `AnalysisBase/Sobolev/CylinderShifts.lean`; 250–450. |
| Q23 — Glue the shifted Sobolev test | Same definition: extend u(t+s,x+y) by uT(x+y) past T−s; prove W1,γ membership, piecewise derivative formulas and initial trace = shifted slice s. Subtract the shifted terminal datum to enter the zero-terminal kernel. | Q22; R2–R3. Equal traces remove the seam jump; raw representative equality is insufficient. | L, `AnalysisBase/Sobolev/CylinderGluing.lean`; 350–500. |
| Q24 — Cross-tested identity and inequality | `hjb-times-m.epsi-delta.shifted`, `transport-against-u.epsi-delta-shifted`, `basic-equality.epsi-delta-shifted`: multiply shifted HJ for ε by mε′ and use Q23 in transport for ε′. | Q12–Q13, Q20, Q22–Q23. Prove every mixed term integrable for the fixed positive parameters. | P, `CrossIdentity.lean`; 200–350. |
| Q25 — Uniform shifted cross bound | `crude-estimate.epsi-delta-shifted`, `estimate.epsi-delta-shifted`, `mDu-advanced`, `cross-estimate`: perform the paper's Young absorptions and use ε′≤ε to control both γ-energy terms. | Q17, Q20, Q24, R7–R8. One constant for all shifts and 0<ε′≤ε≤1. | P, `CrossEstimate.lean`; 350–500. |

Section 3.3, “Additional Estimates” (1948–2038), explicitly says its results are not
used for `weak.exists`. They are not packets on this route.

### D. BV background and the common subsequence

First use: `sec:minty`, particularly lines 2045–2067. These library packets implement
the BV facts the paper invokes; they do not replace its regularization or limit proof.
The older stage-4 plan suggests bypassing BV Poincaré with slice estimates. This plan
instead supplies and applies the **BV terminal-trace Poincaré inequality actually used
at line 2045**.

| Packet / title | Paper label; statement in words and missing work | Dependencies / available step | Placement; lines |
|---|---|---|---|
| Q26a — Periodic anisotropic BV and Sobolev bridge | `sec:minty`, BV convention in Section 2: define the relation with a finite signed time derivative supported in the open cylinder and L1 spatial densities satisfying periodic weak identities. Map Sobolev derivatives to density measures and prove this relation. | R1, R3, R12–R14; the cylinder relation is still missing. | L, `AnalysisBase/BoundedVariation/CylinderBasic.lean`; 250–400. |
| Q26b — Euclidean cell BV and variation comparison | Same BV background: transport the periodic weak identities to open Euclidean cells and assemble their vector derivative, giving the variation estimate needed for box compactness. | Q26a, Q01a–Q01b, R12. BV on a single cell is not the definition of periodic BV. | L, `AnalysisBase/BoundedVariation/CylinderCell.lean`; 300–450. |
| Q27 — Spatial marginal of the time variation | Background for BV traces in `sec:minty`: prove that the spatial projection of the variation of the distributional time derivative is absolutely continuous with respect to Haar measure. Do not assume the premise of signed disintegration. | Q26, integrability of u and the time weak equation; R13 states the downstream theorem. | L, `AnalysisBase/BoundedVariation/CylinderTimeMarginal.lean`; 350–500. |
| Q28a — Scalar interval BV reconstruction | Background for the same trace step: from an L1 interval function with a finite distributional derivative, construct a normalized BV representative and identify its derivative. Use an explicit cumulative-measure normalization suitable for measurable parameter families. | Native one-dimensional BV/measure primitives, R12–R13. | L, `AnalysisBase/BoundedVariation/IntervalRepresentative.lean`; 300–450. |
| Q28b — Interval endpoint limits and Green | Same background: prove the interior endpoint limits, variation bound and scalar Green formula for the normalized representative. Endpoints are limits, not arbitrarily assigned values. | Q28a. | L, `AnalysisBase/BoundedVariation/IntervalTrace.lean`; 200–350. |
| Q29 — Time slices of the cylinder derivative | Background for BV trace/Green: apply signed disintegration, identify almost every fibre derivative, and construct a jointly measurable normalized slice representative. Retain reconstruction and exact integrated variation. | Q27–Q28; R13 supplies disintegration and variation equality. Pointwise existential choices alone do not give measurable traces. | L, `AnalysisBase/BoundedVariation/CylinderTimeSlices.lean`; 300–500. |
| Q30a — Measurable interior time traces | BV trace background at 2045, 2061–2066: construct measurable integrable endpoint traces with averaged interior L1 convergence and a trace norm bound from the measurable slice representative. | Q26, Q28–Q29. No claim that traces commute with arbitrary BV weak-star limits. | L, `AnalysisBase/BoundedVariation/CylinderTrace.lean`; 300–450. |
| Q30b — Trace uniqueness and Sobolev agreement | Same background: prove uniqueness a.e. and agreement of the averaged BV traces with the existing Sobolev traces. | Q30a, R2–R3. | L, `AnalysisBase/BoundedVariation/CylinderTraceAgreement.lean`; 200–350. |
| Q31 — BV temporal Green formula | `green-limit-argument` background: integrate against arbitrary periodic C1 tests, with the **full signed time measure**, terminal minus initial trace, and finite integrals. | Q29–Q30; R3 is the absolutely continuous special case only. | L, `AnalysisBase/BoundedVariation/CylinderGreen.lean`; 300–450. |
| Q32 — BV terminal-trace Poincaré | Invoked explicitly at 2045: bound the bulk L1 norm by terminal trace L1 norm and time variation (hence by full BV variation), for the periodic finite cylinder. Keep the fixed trace term in the estimate. | Q28–Q30; R3 supplies the Sobolev agreement check. | L, `AnalysisBase/BoundedVariation/CylinderTracePoincare.lean`; 200–350. |
| Q33a — Cell and cylinder L1 transport | `sec:minty`, first extraction: prove the L1 norm/convergence and representative correspondence needed to apply Euclidean box compactness to the quotient cylinder, using Q26b's uniform variation comparison. | Q01a, Q26b, R12. This transports values, not spatial traces across a seam. | L, `AnalysisBase/BoundedVariation/CylinderL1Transport.lean`; 250–400. |
| Q33b — Strong L1 subsequence | Same extraction: apply `bv_box_compactness` and Q33a to obtain one strong L1 cylinder subsequence with a Euclidean BV cell limit. Do not yet assert the anisotropic periodic relation for the limit. | Q26b, Q33a, R12. Periodic derivative identities and spatial densities are Q34's work. | L, `AnalysisBase/BoundedVariation/CylinderCompactness.lean`; 300–450. |
| Q34a — Periodic spatial density identification | `sec:minty`, Duε ⇀ Du: pass the original periodic spatial test equations using strong L1 values and separately weak Lα gradients. This rules out a singular spatial derivative in the periodic distributional relation. | Q26a, Q33b, R10; this lemma assumes the weak gradient convergence, which Q37 later extracts. | L, `AnalysisBase/BoundedVariation/CylinderSpatialLimit.lean`; 200–350. |
| Q34b — Limiting signed time derivative | `sec:minty`, du_t: represent the cell BV limit by R12, take its time coordinate measure, and transport it to the quotient cylinder. Extend the time weak identity with spatial cutoffs; no spatial derivative of the cutoff enters that identity. Obtain support and variation bounds. | Q26b, Q33b, R12–R14. Together with Q34a this constructs the limit's anisotropic relation. | L, `AnalysisBase/BoundedVariation/CylinderTimeLimit.lean`; 300–450. |
| Q34c — Interior continuous-test derivative convergence | Same limit: extend convergence from smooth interior tests to compactly supported continuous tests in the **open** cylinder using uniform total-variation bounds. | Q34b, R14. No convergence of variation masses and no convergence against arbitrary closed-cylinder continuous tests is asserted. | L, `AnalysisBase/BoundedVariation/CylinderMeasureLimit.lean`; 200–350. |
| Q35 — Signed measures on the compact spatial torus | `sec:minty`, initial trace extraction: a uniformly variation-bounded sequence has a weak-star subsequence as finite signed measures, tested against continuous functions. | R15 representation/norm, weak-star compactness and separability of the continuous-test space. This is not L1 weak compactness or L∞ weak-star compactness. | L, `AnalysisBase/FunctionalAnalysis/SignedMeasureCompactness.lean`; 300–500. |
| Q36a — Positivity closure for varying densities | `sec:minty`, du_t+gλ≥0, initial trace positivity and the later h≤gλ step: pass positivity through continuous compact-support tests and weak Lp density convergence. Instantiate on the open cylinder for interior limits and the compact spatial torus for endpoint limits. | R10, R13, R16; R14 covers only a planar fixed-density case. | L, `AnalysisBase/BoundedVariation/MeasurePositivityLimit.lean`; 250–400. |
| Q36b — Jordan density domination | Same steps: from signed-measure domination by a nonnegative Lp density, deduce absolute continuity and the pointwise bound of the dominated Jordan part, and identify the singular-part sign. | R13 decomposition; Q36a supplies the limit application. | L, `AnalysisBase/BoundedVariation/MeasureDomination.lean`; 250–400. |
| Q37 — Full BV bound and joint extraction | `sec:minty`, 2045–2057: apply Q32 using uε(T)=uT, Q17/Q21 and Q26, then Q33 and reflexive extraction. Choose one decreasing sequence εn→0 and one common subsequence for mε, uε, Duε and (uε,t)⁻, retaining all uniform estimates. | Q11, Q17, Q20–Q21, Q26, Q32–Q34, R10. m weak Lβ, u strong L1, Du weak Lα, negative time part weak Lβ′. | P, `LimitExtraction.lean`; 250–450. |
| Q38 — The first three regularity bounds | `integrability.further.m`, `integrability.further.du`, `integrability.further.ut`: show m≥0, identify Du, pass positivity of uε,t+(uε,t)⁻ and deduce ν+gλ≥0, hence ν⁻≤gλ. | Q34, Q36–Q37, R10. Record nonnegative singular time part separately from the Lβ′ density bound. | P, `LimitRegularity.lean`; 200–350. |
| Q39 — Initial trace measure and its positive part | `sec:minty`, 2061–2066: further extract uε(0)λ ⇀* a signed measure A. Weakly extract the positive trace densities in Lβ′; prove A⁺ is dominated by that density limit. Keep A distinct from tr0 u. | Q17, Q20, Q35–Q37; Q36 for domination. The limit of positive parts need not equal the positive part of A. | P, `InitialTraceLimit.lean`; 200–350. |

The nontrivial unproved background in Q27–Q34 is a real blocker for the source route.
R12 alone does not furnish time traces or exclude singular spatial derivatives. The
packet estimates are least secure at the slice identification and periodic-cell assembly;
these need early statement review before they become implementation tasks. No added
compactness, trace-existence, or spatial-density hypothesis is permitted in the capstone.

### E. Minty's inequality with both endpoint defects

Paper order: `variational-ineq-epsi` (2069–2077), convergence discussion (2078),
`green-limit-argument` (2081–2094), continuous-test extension and `weak-sol` (2095–2106).

| Packet / title | Paper label; statement in words and missing work | Dependencies / available step | Placement; lines |
|---|---|---|---|
| Q40 — Fixed comparison coefficients | `variational-ineq-epsi`: for continuous nonnegative comparison density μ and C1 value υ with υ(T)=uT, prove H(test) ∈ Lβ′, μDpH(test) ∈ L^(α′β′) ⊂ Lα′, and all limiting VI integrands integrable. Leave μ(0) unrestricted. | Q01, Q03, Q06, Q38; R6–R7, R9. This uses bounded test fields; do not incorrectly use only the operator's Lγ′ flux conclusion. | P, `ComparisonIntegrability.lean`; 200–350. |
| Q41 — Minty expansion and vanishing ε terms | `variational-ineq-epsi`: for the Q40 comparison pair with υ(T)=uT, use monotonicity to move Aε to the test pair, expand, and make the ε terms vanish with bounded C1 derivatives and the **uniform L1 derivative bounds** from Q17/Q21, as in the paper. | Q08–Q11, Q17, Q21, Q37, Q40; R16 finite-ε algebra. | P, `MintyExpansion.lean`; 200–350. |
| Q42 — Smooth endpoint-defect identity | `green-limit-argument`: use Sobolev Green before the limit and BV Green after it, obtaining the three-term limit displayed below for smooth comparison densities. | Q31, Q34, Q37, Q39; R3. Do not impose μ(0)=m0 yet. | P, `SmoothEndpointLimit.lean`; 200–350. |
| Q43 — Uniform approximation of continuous comparisons | Approximation sentence after `green-limit-argument`: approximate continuous periodic cylinder densities uniformly on the **closed** cylinder by C1 periodic densities, preserving nonnegativity when needed and convergence of both endpoint restrictions. | R1, periodic smoothing/continuous approximation primitives. No demand for an exactly preserved merely continuous initial datum. | L, `AnalysisBase/Sobolev/CylinderContinuousApproximation.lean`; 300–500. |
| Q44 — Continuous endpoint limit and VI | `weak-sol`: extend Q42 by Q43 and uniform variation/trace bounds, combine Q40–Q41 with weak bulk pairings, and only then set μ(0)=m0. The initial defect cancels, the terminal defect remains. | Q17, Q20–Q21, Q38–Q43, R10. Return the native-cylinder VI with its actual BV traces. | P, `MintyLimit.lean`; 250–450. |

With λ the cylinder measure, τ = du_t, A the weak-star limit of initial trace measures,
and a,b the actual interior traces of u, the required Q42/Q44 identity is

\[
\lim_n\int_Q\mu\,(u_{\varepsilon_n})_t\,d\lambda
=\int_Q\mu\,d\tau
+\int_{\mathbb T^d}\mu(T)(u_T-b)
+\int_{\mathbb T^d}\mu(0)a-\int_{\mathbb T^d}\mu(0)\,dA.
\]

Neither A=aλ nor b=uT follows from bulk convergence. The boundary term already in Aε
contributes +∫m0 dA. Cancellation uses μ(0)=m0 **after** the continuous-density limit is
proved. Requiring smooth μ with that exact datum would exclude general continuous m0.
The sign and survival of the terminal defect are part of the challenge contract.

### F. Shifted integrability, conditional fifth bound, and challenge assembly

Paper order: `integrability.further.mdu` (2108–2123),
`integrability.further.H` (2125–2139), proof end (2140), then packaging `weak.exists`.

| Packet / title | Paper label; statement in words and missing work | Dependencies / available step | Placement; lines |
|---|---|---|---|
| Q45 — Bounded-weight weak power lower semicontinuity | `integrability.further.mdu`: for 1<p<∞ and a bounded nonnegative measurable weight w, prove weak Lp lower semicontinuity of ∫w‖v‖^p, with finite integrals. | R16 gives the abstract convex-lsc theorem; establish convexity and strong continuity/lsc of this functional. | L, `AnalysisBase/Lp/WeightedPowerLowerSemicontinuity.lean`; 250–450. |
| Q46 — The two limits and density truncation | `integrability.further.mdu`: first ε′→0 at fixed ε and shift in Q25, pairing mε′ with the fixed Lβ′ coefficient. Then truncate m by min(m,N), let ε→0 using Q45 and Q22, and finally N→∞ by monotone convergence. Change variables to the paper's backward-shift formula. | Q22, Q25, Q37–Q38, Q45. Constant independent of every shift; s=T handled. | P, `ShiftedLimitEstimate.lean`; 300–500. |
| Q47 — Tangent Hamiltonian positive-part estimate | `integrability.further.H`, first half: assuming 3, define hε = −uε,t + H(z,Du,0) + DpH(z,Du,0)·(Duε−Du). Use convexity, regularized HJ and the density deviation bound to obtain a uniform Lβ′ bound on hε⁺. | Q02, Q12, Q17, Q21, Q38. Prove measurability and integrability at limiting Du; (α/β′)β′=α. | P, `HJPositiveEstimate.lean`; 250–400. |
| Q48 — Conditional measure limit | `integrability.further.H`, second half: weakly extract hε⁺, pass hε against compactly supported continuous tests in the open cylinder using DpH(z,Du,0) ∈ Lα′ and weak Duε convergence, then infer (−τ+H(z,Du,0)λ)⁺ has an Lβ′ density. | Q34, Q36–Q38, Q47, R10. Further subsequences retain the already selected m,u,Du,τ and traces. | P, `HJPositiveLimit.lean`; 250–450. |
| Q49 — Native-cylinder existence theorem | `weak.exists`: combine Q44, Q46 and the implication Q47–Q48 to give all five conclusions with 3 conditional on the same witnesses, under 1,2 and 7A∨7B. | Q38–Q39, Q44, Q46, Q48. No strengthened data or terminal trace equality. | P, `VIExistenceNative.lean`; 150–250. |
| Q50a — Raw representatives and signed measure transport | `def.weak.sol`, challenge `Cylinder.IsBVCylinder`: choose Borel cell representatives of u,m,Du; transport τ as a finite signed measure supported on the challenge's half-open spatial cell and open time interval. | Q01, Q26–Q27, Q49; R13–R14. Support and null-set statements must survive the cell section. | P, `BVMeasureBridge.lean`; 300–450. |
| Q50b — Weak equations, traces and signed Green transport | Same challenge predicate: transfer test derivatives and coordinate weak equations, actual endpoint trace integrability and full Green identity. Prove signed integral = Jordan difference on the integrable tests. | Q01b, Q30–Q31, Q50a; R13–R14. | P, `BVChallengeBridge.lean`; 300–450. |
| Q51a — Ambient-volume decomposition and regularity | `integrability.further.m`, `.du`, `.ut`, `.H`: transfer density/coordinate-gradient Lp bounds, the Radon–Nikodym density relative to ambient volume, and singular-part sign, including the conditional HJ bound. | Q38, Q48–Q50; R13. | P, `RegularityChallengeBridge.lean`; 250–400. |
| Q51b — Every fractional-part shift | `integrability.further.mdu`: transfer the native shifted-energy estimate through `Int.fract`, with integrability and one bound for every time and spatial shift; preserve the open interval (s,T). | Q01a, Q22, Q46, Q50a. | P, `ShiftChallengeBridge.lean`; 250–400. |
| Q51c — Comparison tests and finite VI transport | `weak-sol`: convert the challenge comparisons, with both prescribed endpoint data, to native tests and transfer the inequality. Full integrability from Q40 gives the challenge's measurable/integrable-negative-part/conditional-inequality contract. | Q01b–Q01c, Q40, Q44, Q50b, Q51a. | P, `VIChallengeBridge.lean`; 200–350. |
| Q52 — Exact target closure | `weak.exists`: expose the proof with the unchanged signature of `TimeDependentMFGChallenge.Theorems.weak_exists`, using the paper Spec definitions and Q49–Q51. | Q49–Q51. Future checker must compare the unchanged independent challenge; this plan does not run it. | P, `MainTheorems.lean`; 50–150. |

For Q46, there is no simultaneous weak–weak product limit and no diagonal extraction over
uncountably many shifts. Fix a shift, use the same common subsequence and uniform constant,
then quantify over it. Finite limiting nonnegative energy proves integrability; a numerical
Bochner integral alone would not do so.

For Q48, the measure's positive part is the object controlled. The challenge expresses it
as nonnegative singular part of τ plus Lβ′ membership of
max(−timeDerivAC(τ)+H(z,Du,0),0). The ambient-volume decomposition must be connected to
the restricted-cylinder calculation. Strong Hamiltonian convergence is not supplied or needed.

## 4. Boundaries and unresolved checks

The following are implementation/review obligations, not additional theorem assumptions:

1. **Model equivalence.** The challenge uses `Fin d → ℝ` with its sup norm, dotProduct,
   raw spatially periodic functions, a half-open unit cube and restricted ambient volume.
   The library uses Euclidean momentum and a quotient torus with normalized Haar measure.
   Q01 and Q50–Q51 must prove the measure, derivative, norm, representative and trace bridges.
   A measurable cell section is not smooth across its seam. No unproved global smoothness
   or absence of seam terms may be inferred from it.
2. **Honest nonlinear and signed integrals.** Show each integrand is measurable and integrable
   before algebra or inequality manipulation. Derive DpH measurability from the genuine
   derivative; do not rely on `fderiv` outside differentiability points. Signed continuous
   tests need integrability against both Jordan parts on their actual support.
3. **BV closure is anisotropic.** Uniform BV alone does not give the Lα spatial density,
   and bulk L1 does not give endpoint trace convergence. Q34 and Q39 are separate requirements.
   The spatial marginal premise in R13 cannot be silently bundled into the definition.
4. **Constants and ranges.** Uniform estimates use 0<ε≤1 and cross estimates
   0<ε′≤ε≤1. Constants precede ε, ε′ and the shifts. No γ≥2, strict density positivity,
   smooth m0, separated Hamiltonian, or later deviation hypothesis is introduced.
5. **Same solution in the optional conclusion.** Prove the Assumption-3 implication after
   fixing the core witnesses. Passing to another subsequence for hε⁺ preserves their limits;
   constructing an unrelated solution under Assumption 3 would not close the target.
6. **Size uncertainty.** The 64 rows are bounded implementation units, not a time estimate.
   Q26–Q34 and Q50–Q51 require the earliest detailed statement checks; actual Lean elaboration
   may expose further small adapters. None of their signatures was tested in this task.

This route excludes `weak.is.strong`, the general BV maximum/chain rule, maximal value
functions, uniqueness, one-sided BV recovery, and `strong.exists`. The graph's source gaps
in the essential-supremum lemma and later test-enlargement arguments do not block Section 3.
The registry's unreviewed inventory does not certify fidelity. This task records no approvals,
audits, ledger updates or proof statuses and changes no Lean source or challenge.
