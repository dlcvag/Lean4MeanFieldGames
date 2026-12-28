# Ekeland–Témam: remaining-work plan

Reading snapshot: 20 November 2026, project commit
`ce5134bd7c71a6b990eeb3b2a5ed4f7f77a2d7f9`.

The task packet says **67 missing results**, but the supplied classified inventory has
**98 rows with `status = missing`**, out of 161 rows. This plan accounts for all 98:
3 in I, 11 in III, 17 in IV, 32 in V, 13 in VI, and 22 in VII. The CSV is stale in
several places: source declarations now exist for many of those rows. Do not dispatch
98 new proofs, or interpret 67 as a verified count of the remaining proof obligations.

This is a source-reading plan, not a passing audit or a build report. **Source present**
below means that the declaration and its hypotheses were found in this checkout; it
does not establish that it compiles, that its independent challenge is checked, or
that its fidelity review is current. **Partial** means useful implementation exists
but does not export all of the inventory statement. **New** means no complete target
was found in the searched sources, not a proof that none exists anywhere.

The inventory's short descriptions supply the book labels, pages and intended claims.
The registered scan, `literature/books/foundations/EkelandTemam1999.pdf`, is absent from
this clone. Consequently the summaries below preserve the inventory's intent, but are
not substitutes for recovering every standing hypothesis from the book before making
a challenge. Scope discrepancies are left visible. No proposed Lean signatures are
included; all proposed statements and proof routes are **not compiled**.

## Evidence and conventions

- Inventory: `paper_registry/inventory/EkelandTemam1999-classified.csv`, SHA-256
  `a21ec7748cb9cdd9c14f726ba7bea0496788ed505a662e69d1302055807a81f1`.
- Pinned Mathlib: `074063781836922cb02701cd12943c9f51731afa`.
- Pinned TauCeti: `1f9b4414105d86e487a4ac4c3d3397076a44d0d2` (`v4.35.0`). Both
  source checkouts' HEADs agree with `lake-manifest.json`.
- Paths in the asset tables are repository-relative. `M/` abbreviates
  `.lake/packages/mathlib/Mathlib/`; `T/` abbreviates
  `.lake/packages/TauCeti/TauCeti/`; `A/` abbreviates `lean/AnalysisBase/`.
  These are path abbreviations, not declaration-name abbreviations.
- Use real normed/Banach/Hilbert spaces for the abstract book results. Use restricted
  Lebesgue measure on explicit open subsets of Euclidean space for boundary PDE, and
  concrete finite cylinders for parabolic problems, as `plan.md` §14 requires.
  A torus, interval or box prototype does not cover a theorem about arbitrary smooth
  domains. General-measure integral lemmas can be shared with those concrete instances.
- Reuse dependencies through the project's permitted interface/specification layer;
  do not copy Mathlib or TauCeti code. A new bridge, wrapper or hypothesis correction
  is future work, not authorization here to change `Spec/`, challenges or the inventory.
- Keep properness, finiteness of infima, integrability, derivative existence, positive
  step sizes and nonzero denominators explicit. An ordinary real integral must not
  stand for an extended integral which may equal infinity.

Difficulty describes the remaining work after using the named assets: **easy** is
mostly a source/challenge correspondence or short assembly; **medium** needs a new
bridge or substantial mathematical assembly; **hard** needs missing analytic theory,
a topology/geometry construction, or a source-statement discrepancy resolved first.
Packet sizes count inventory statements, not internal lemmas or prerequisite projects.

### MFG relevance

The only nonempty `used_by` cells among these 98 rows are IV.1.2 and IV.5.1, both
`GomesRicciardi2026`. The registry identifies that paper as *Time Dependent First-Order
Mean Field Games with Neumann Boundary Conditions*. Mark these **direct-map** uses;
the registry file does not itself provide theorem-level dependency certificates.

**Shared-analysis** means a plausible reusable prerequisite, not an established use of
this exact ET result. In `paper_registry/GomesUcer2026.toml`, `weak.exists`,
`prop:regularized-solutions`, and `thm:monotone.abstract-weak` explicitly involve
p-Laplacian regularization and monotone variational inequalities; `lem:upsilon-improved`
and `lem:hjb-limsup` involve BV test functions and approximation. The registry titles
of `FerreiraGomesUcer2025` and `FerreiraGomesTada2021` also identify monotonicity methods
and weak time-dependent MFG solutions. These support prioritizing Sobolev, integral
duality and compactness infrastructure, not declaring minimal surfaces, elasticity
or Uzawa convergence to be requirements of those papers. **Book-only** means no
specific registered MFG use was located; it remains an identified use under §14.

## Shared abstract assets

| ID | Declarations actually found | Source and limitation |
|---|---|---|
| C0 | `AnalysisBase.Convex.IsProper`, `AnalysisBase.Convex.subdifferential`, `AnalysisBase.Convex.conjugate` | `A/Spec/Convex/Basic.lean`; continuous real dual and `EReal`, with finite-point guards in the subdifferential. |
| C1 | `AnalysisBase.Convex.fenchel_moreau`, `AnalysisBase.Convex.biconjugate_greatest_minorant`; `TauCeti.fenchelConjugate_flip_fenchelConjugate_eq` | `A/Convex/Biconjugation.lean`; `T/Analysis/Convex/FenchelMoreau.lean`. TauCeti uses a represented dual pairing and convex real epigraph; a bridge to C0 is needed before reuse. It is not automatically the same conjugate definition. |
| C2 | `AnalysisBase.Convex.exists_minimizer_of_reflexive`, `AnalysisBase.Convex.minimizer_unique_of_strictConvexOn`, `AnalysisBase.Convex.isMinOn_iff_variational_inequality`, `AnalysisBase.Convex.isMinOn_add_iff_mixed_variational_inequality` | `A/Convex/EkelandTemamBasics.lean`; direct method and first-order/mixed optimality, with coercivity, convexity and actual directional derivatives. |
| C3 | `AnalysisBase.Convex.weak_duality`, `AnalysisBase.Convex.perturbation_conjugate`, `AnalysisBase.Convex.perturbation_proper_convex_supported`; `AnalysisBase.Convex.sum_comp_subdifferential` | `A/Convex/FenchelRockafellar.lean`, `A/Convex/Optimality.lean`; check continuity qualification and finite values for each application. |
| C4 | `IsSaddlePointOn.swap_left`, `IsSaddlePointOn.swap_right`, `isSaddlePointOn_iff`, `isSaddlePointOn_value`; `Sion.exists_isSaddlePointOn`; `AnalysisBase.Convex.sion_minimax` | `M/Order/SaddlePoint.lean`, `M/Topology/Sion.lean`, `A/Convex/Minimax.lean`; Sion needs the stated compact side and semicontinuity, not just boundedness in norm. |
| C5 | `PointedCone.isClosed_dual`, `ProperCone.hyperplane_separation_point`, `ProperCone.dual_flip_dual` | `M/Analysis/Convex/Cone/Dual.lean`; closed-cone separation and bipolarity, with pairing/topological hypotheses. Cone sign conventions must match the Lagrangian. |
| C6 | `WeakDual.isCompact_closedBall`, `WeakDual.isCompact_of_bounded_of_closed`, `WeakDual.isSeqCompact_closedBall`; `NormedSpace.inclusionInDoubleDual`, `NormedSpace.inclusionInDoubleDualWeak` | `M/Analysis/Normed/Module/WeakDual.lean`, `DoubleDual.lean`; sequential compactness requires the relevant separable predual. Banach–Alaoglu alone gives compactness, not a subsequence in every weak-* space. |
| C7 | `AnalysisBase.FunctionalAnalysis.le_liminf_of_weakly_tendsto_of_convexOn`, `AnalysisBase.FunctionalAnalysis.exists_tendsto_convexHull_tail_of_weakly_tendsto` | `A/FunctionalAnalysis/WeakClosure.lean`; convex weak lower semicontinuity and Mazur combinations, not boundary regularity or weak-* sequential compactness. |

Focused searches of the pinned TauCeti convex-analysis files found useful conjugacy
and subdifferential theory, but no complete Ekeland, cone-program stability, general
Lagrangian minimax or nonreflexive generalized-primal theorem replacing the project
results below. Mathlib supplies separation, cones, compactness and Sion. The per-row
project declarations are therefore the first reuse targets.

## Abstract packets, in dependency order

### F1 — Ekeland perturbations (2 statements)

Setting: real Banach space; closed nonempty subsets of its product with the real line.
Prerequisites: C0 and `AnalysisBase.Convex.ekeland_variational_principle_real` in
`A/Convex/Ekeland.lean`. Difficulty: **easy**, since both requested conclusions are
already exported in `A/Convex/EkelandTemamComplements.lean`. MFG: **book-only** for
these exact forms; almost-critical-point constructions could be reused later.

| Book label | Statement in words | Existing declaration; remaining work |
|---|---|---|
| Proposition I.6.1 (p.29) | A nonempty closed set bounded below in height has a maximal point for the Bishop–Phelps cone order. | **Source present:** `AnalysisBase.Convex.exists_cone_maximal`. Covers the Banach product formulation with positive cone slope. Reconcile the inventory's looser “complete metric or Banach” wording; do not omit nonemptiness. |
| Corollary I.6.1 (p.30) | Near an epsilon-minimizer there is a point with no larger value, displacement at most square-root epsilon and derivative norm at most square-root epsilon. | **Source present:** `AnalysisBase.Convex.ekeland_gateaux_sqrt`. This is the single-point result the CSV says is absent, using a real-valued l.s.c. bounded-below function and continuous-linear Gâteaux derivative. Only correspondence/status work remains for that setting. |

### F2 — Geometry and first-order conditions of saddle points (4 statements)

Setting: real normed spaces, real-valued Lagrangians and convex feasible sets; the
product identity itself only needs an ordered codomain. Prerequisites: C2, C4.
Difficulty: **easy**, all four have public source implementations in
`A/Convex/SaddlePoints.lean`. MFG: **shared-analysis**, for converting variational
optimality to inequalities; no exact use recorded.

| Book label | Statement in words | Existing declaration; remaining work |
|---|---|---|
| Proposition VI.1.4 (p.168) | The saddle set factors as the product of its two component sets. | **Source present:** `AnalysisBase.Convex.saddlePointSet_eq_prod`; source/challenge correspondence only. |
| Proposition VI.1.5 (p.169) | The saddle components are convex; strict convexity or concavity makes the corresponding component unique. | **Source present:** `AnalysisBase.Convex.convex_saddlePointComponents`, `AnalysisBase.Convex.subsingleton_saddlePointFst_of_strictConvexOn`, `AnalysisBase.Convex.subsingleton_saddlePointSnd_of_strictConcaveOn`. Preserve existence separately from “at most one.” |
| Proposition VI.1.6 (p.169) | A differentiable convex-concave saddle is characterized by its two variational inequalities. | **Source present:** `AnalysisBase.Convex.isSaddlePointOn_iff_variational_inequalities`; actual directional `HasDerivAt` hypotheses are provided, not an unguarded `fderiv`. |
| Proposition VI.1.7 (p.170) | Adding a nonsmooth convex-concave term gives the corresponding mixed variational inequalities. | **Source present:** `AnalysisBase.Convex.isSaddlePointOn_add_iff_mixed_variational_inequalities`; real-valued nonsmooth term. If the source includes infinite values, that extension must be compared explicitly. |

### F3 — Perturbation stability and the Lagrangian (4 statements)

Setting: real normed spaces, proper convex l.s.c. extended-real perturbation on their
product and the continuous dual. Prerequisites: C0–C4, F2. Difficulty: **easy** for
correspondence, with **medium** topology review: dual normality and dual stability
must refer to the weak-* topology and the canonical primal embedding. MFG:
**shared-analysis**, especially the duality route behind the two direct-map IV rows.
Source for every declaration in this packet: `A/Convex/Lagrangian.lean`.

| Book label | Statement in words | Existing declaration; remaining work |
|---|---|---|
| Corollary III.2.1 (p.52) | Mutual normality and primal/dual solvability are equivalent to mutual stability. | **Source present:** `AnalysisBase.Convex.normal_solvable_iff_stable`; its dual stability requires a subgradient in the image of the primal space, not an arbitrary bidual point. |
| Lemma III.3.1 (p.55) | The Lagrangian is concave and upper semicontinuous in the dual variable, and convex in the primal variable for convex perturbations. | **Source present:** `AnalysisBase.Convex.lagrangian_concave_and_upperSemicontinuous` and `AnalysisBase.Convex.lagrangian_convex_fst`; extended-real convexity is expressed by real epigraphs. |
| Proposition III.3.1 (p.57) | A saddle pair is equivalent to primal and dual optimality with zero gap. | **Source present:** `AnalysisBase.Convex.isSaddlePointOn_lagrangian_iff`; compare the same sign for the conjugate and dual variable. |
| Proposition III.3.2 (p.57) | Under primal stability, every primal minimizer extends to a saddle pair, and conversely. | **Source present:** `AnalysisBase.Convex.primal_optimal_iff_exists_saddlePoint_of_stable`; stability is nonempty subdifferential of the value function at zero. |

### F4 — Cone constraints and multipliers (6 statements)

Setting: real normed spaces, closed convex feasible set, closed cone in the constraint
space, scalarwise l.s.c. cone-convex map; reflexive primal space for existence;
`Fin m → ℝ` for finitely many inequalities. Prerequisites: C0–C5, F2–F3.
Difficulty: **medium**: most proofs are present, but the general saddle/multiplier
equivalence still needs an exported assembly without importing unnecessary coercivity.
MFG: **shared-analysis** for positivity constraints; Slater interior in the selected
function-space topology must be proved, not assumed from pointwise positivity.

| Book label | Statement in words | Existing declaration; remaining work |
|---|---|---|
| Lemma III.5.1 (p.64) | Cone-constrained fibers and their joint feasible set are closed and convex. | **Source present:** `AnalysisBase.Convex.isClosed_convex_coneConstraint_sets` in `A/Convex/ConeConstraints.lean`; scalarwise l.s.c. is a substantive hypothesis. |
| Lemma III.5.2 (p.65) | The objective plus feasible-set indicator is proper, convex and l.s.c. | **Source present:** `AnalysisBase.Convex.conePerturbation_proper_lsc_convexOn`, same file; real-valued objective and nonempty base A. Joint feasibility follows at (u, B u); feasibility of the zero-perturbation fiber is not assumed. |
| Proposition III.5.1 (p.66) | Slater qualification gives stability, zero gap and dual attainment when the primal value is finite. | **Partial assembly:** `AnalysisBase.Convex.coneValueFunction_proper_convex_supported_of_slater`, same file, exports properness/convexity/support of the value function. Combine F3 for the advertised dual optimum; do not erase its lower-finiteness premise. |
| Proposition III.5.2 (p.66) | Coercivity on a reflexive space adds a primal optimum to Slater duality. | **Source present:** `AnalysisBase.Convex.cone_strong_duality_of_reflexive_coercive`, same file, includes both solutions, equality and complementary slackness. |
| Theorem III.5.1 (p.68) | Under Slater, primal minimizers are characterized by a cone-dual multiplier, saddle inequalities and complementary slackness. | **Partial:** the preceding support theorem and F3 supply the route, and the coercive theorem supplies a stronger-hypothesis case. The multiplier extraction is currently a private helper in `ConeConstraints.lean`; a public general equivalence is not exported there. Prove the algebraic converse and extract the forward implication without assuming reflexivity/coercivity. |
| Theorem III.5.2 (p.69) | For finitely many convex inequalities, optimality is equivalent to nonnegative multipliers, feasibility, slackness and Lagrangian minimization. | **Source present:** `AnalysisBase.Convex.kuhn_tucker`, same file. The primal space may be normed; it is the number of constraints that is finite. Its docstring reports a sign typo in the printed formula; verify it against the scan before final fidelity acceptance. |

### F5 — Coercive minimax (3 statements)

Setting: nonempty closed convex subsets of real reflexive spaces, separately
convex-concave and l.s.c.-u.s.c. real Lagrangian. Prerequisites: C2, C4, C6–C7, F2.
Difficulty: **medium**, principally the VI.2.4 hypothesis discrepancy rather than
the two already-exported results. MFG: **shared-analysis** for VI existence, without
a registered dependency on these exact strengthened minimax variants.

| Book label | Statement in words | Existing declaration; remaining work |
|---|---|---|
| Proposition VI.2.2 (p.173) | Coercivity in each variable yields a saddle point and attained minimax equality. | **Source present:** `AnalysisBase.Convex.exists_isSaddlePointOn_of_coercive` in `A/Convex/MinimaxCoercive.lean`; coercive/anti-coercive fixed slices and both reflexivity assumptions are explicit. |
| Proposition VI.2.3 (p.175) | Boundedness of the primal set or a coercive primal slice yields one-sided attained minimax. | **Source present:** `AnalysisBase.Convex.minimax_min_sup_of_coercive_left`, same file. It concludes a primal minimizer of the supremum in the extended-real sense, allowing value +∞; a finite optimum needs upper finiteness. Do not claim dual attainment from this theorem alone. |
| Proposition VI.2.4 (p.176) | Envelope coercivity and anti-coercivity yield minimax, in the inventory's formulation. | **Partial / compare source:** `AnalysisBase.Convex.exists_isSaddlePointOn_of_weak_coercive`, same file, instead assumes bounded primal set or a fixed coercive slice, plus anti-coercivity of the infimum envelope (or bounded dual set). It does not establish the CSV's weaker supremum-coercivity premise. Recover the printed statement; if the inventory is right, supply a new compact-sublevel argument and check finiteness. Do not silently substitute the existing theorem. |

### F6 — Recovering perturbations from Lagrangians (4 statements)

Setting: real normed primal and constraint spaces, continuous dual with weak-* closed
convex dual feasible set. Prerequisites: C0–C1, C4–C6, F3 and F5. Difficulty:
**easy** source reuse, **medium** for the weak-* versus norm correspondence.
MFG: **shared-analysis** for dual formulations, no specific registry dependency.
Source: `A/Convex/PerturbationLagrangian.lean`.

| Book label | Statement in words | Existing declaration; remaining work |
|---|---|---|
| Lemma VI.4.1 (p.182) | Taking the supremum of affine perturbations gives a convex l.s.c. function of the perturbation. | **Source present:** `AnalysisBase.Convex.lagrangianPerturbation_convex_lsc_right`; no new analytic lemma needed. |
| Lemma VI.4.2 (p.182) | Convexity and l.s.c. in the primal variable make that perturbation jointly convex and l.s.c. | **Source present:** `AnalysisBase.Convex.lagrangianPerturbation_convex_lsc`; closed primal constraint set is explicit. |
| Proposition VI.4.1 (p.183) | The perturbation primal/dual objectives agree with the Lagrangian inf-sup/sup-inf objectives. | **Source present:** `AnalysisBase.Convex.lagrangianPerturbation_duality_eq`; weak-* u.s.c. and weak-* closedness must be retained. This identifies formulations, rather than asserting strong duality without qualification. |
| Lemma VI.4.3 (p.183) | Existence of a finite perturbation slice continuous at zero is equivalent to boundedness of every superlevel of a dual slice. | **Source present:** `AnalysisBase.Convex.lagrangianPerturbation_continuousAt_zero_iff`; the exported statement existentially quantifies the base point on both sides. A fixed-point variant needs comparison/assembly if that is required by the book. |

### F7 — Cone duality via minimax (2 statements)

Setting: the normed-space cone program of F4 with weak-* dual, fixed nonempty closed
convex cone. Prerequisites: F4, F6 and C5. Difficulty: **easy**, both conclusions
are public in `A/Convex/PerturbationLagrangian.lean`. MFG: **shared-analysis**,
subject to the same Slater-interior caveat as F4.

| Book label | Statement in words | Existing declaration; remaining work |
|---|---|---|
| Lemma VI.4.4 (p.184) | Slater interior membership is equivalent to decay to minus infinity along unbounded dual-cone directions. | **Source present:** `AnalysisBase.Convex.slater_iff_polar_anticoercive`. Preserve the positive dual-cone sign and the restricted filter at infinity. |
| Proposition VI.4.2 (p.184) | Slater gives cone-program strong duality with attained dual value through the Lagrangian. | **Source present:** `AnalysisBase.Convex.cone_constrained_lagrangian_strong_duality`; match its extended-real equality with any finite-value formulation before claiming a finite optimum. |

### F8 — Relaxation and generalized bidual minimizers (2 statements)

Setting: real normed space for epigraph closure; nonreflexive real Banach space and
its weak-* bidual for generalized primal solutions. Prerequisites: C0–C1, C6, F3.
Difficulty: **hard** for the bidual half: compactness, relaxation of the full
perturbation and the precise recovery/cluster-point statement must be assembled.
MFG: **book-only** for the bidual theorem; relaxation machinery may support linear
growth variational problems, but no exact MFG use is recorded.

| Book label | Statement in words | Existing declaration; remaining work |
|---|---|---|
| Proposition I.3.2 (p.16) | With a continuous affine minorant, the Gamma-regularized epigraph is the closed convex hull of the original epigraph. | **Source present:** `AnalysisBase.Convex.real_epigraph_biconjugate_eq_closure_convexHull` in `A/Convex/EkelandTemamComplements.lean`; C1 and Mathlib `closedConvexHull_eq_closure_convexHull` in `M/Analysis/Convex/Topology.lean` fix the identification. |
| Proposition III.6.1 (p.70) | The generalized bidual primal attains the common primal/dual value, with a weak-* cluster characterization of minimizing sequences under the book's hypotheses. | **New assembly:** C1, C6, F3 provide conjugacy and compactness. No public complete theorem found. Need the bidual perturbation/constraint extension, bounded minimizing nets or sequences, value preservation and recovery. Finite-set Goldstine arguments exist only as private helpers in `A/FunctionalAnalysis/Separability.lean`, `ReflexiveGeneral.lean`, and `EberleinSmulian.lean`; no reusable public Goldstine API was located in the searched trees. Do not infer subsequential convergence without a separability/metrizability premise, nor attainment without the book's compactness/coercivity hypotheses. |

## Integral, Sobolev and PDE assets for the application packets

Each row below is a prerequisite catalog entry, not an additional ET statement.
Packet tables refer to these IDs; the full declaration names are given here once.

| ID | Declarations actually found | Source and limitation |
|---|---|---|
| I1 | `AnalysisBase.Convex.conjugate_integral`, `AnalysisBase.Convex.conjugate_extended_integral` | `A/Convex/IntegralConjugate.lean:726,384`; sigma-finite measure, separable real inner-product target, Hölder-conjugate exponents including L¹–L∞. First requires integrability along every primal Lp element. Second controls all negative parts and requires one integrable point. These evaluate conjugates at integral-pairing functionals, not independently identify the entire vector-valued Lp dual. |
| I2 | `AnalysisBase.Convex.fenchel_rockafellar`, `AnalysisBase.Convex.primal_minimizer_has_dual_partner`, `AnalysisBase.Convex.zero_gap_iff_subgradients`, `AnalysisBase.Convex.subgradients_certify_optima`, `AnalysisBase.Convex.optima_satisfy_subgradients_of_strong_duality` | `A/Convex/FenchelRockafellar.lean:726`, `A/Convex/Optimality.lean:380,109,166,195`; abstract duality/optimality. Every PDE application must construct its continuous operator, qualify the domain and identify its adjoint. |
| I3 | `AnalysisBase.Convex.conjugate_norm_rpow`, `AnalysisBase.Convex.conjugate_norm`, `AnalysisBase.Convex.conjugate_indicator`, `AnalysisBase.Convex.conjugate_translate_add_linear`, `AnalysisBase.Convex.conjugate_sum_attained`, `AnalysisBase.Convex.affine_constraint_conjugate` | `A/Convex/PowerConjugate.lean:22`, `Calculus.lean:456,441,507,701`, `AffineConstraint.lean:24`; pointwise and affine constraint algebra, not a PDE divergence/traction calculation. |
| I4 | `AnalysisBase.Convex.fenchel_young`, `AnalysisBase.Convex.fenchel_equality`, `AnalysisBase.Convex.integral_le_liminf_of_weakly_tendsto_caratheodory` | `A/Convex/Conjugate.lean:54,85`, `WeakLowerSemicontinuityCaratheodory.lean:198`; weak integral l.s.c. assumes integrability of the sequence and limit and bounded real integrals. It is not BV area relaxation. |
| L1 | `AnalysisBase.Lp.exists_representer_of_sigmaFinite`, `AnalysisBase.Lp.aestronglyMeasurable_nemytskii`, `AnalysisBase.Lp.memLp_nemytskii` | `A/Lp/DualitySigmaFinite.lean:331`, `Nemytskii.lean:54,77`; representer theorem is scalar real Lp, 1 ≤ p < ∞. A finite-vector representer bridge is still an explicit obligation where needed. |
| W1 | `TauCeti.W1p0`, `TauCeti.w1p0Submodule`, `TauCeti.W1p0.valueL`, `TauCeti.W1p.gradientL`, `TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball` | `T/Analysis/Sobolev/W1p/Zero.lean`, `W1p/Basic.lean`, `Poincare/W1p0.lean:111`; actual zero-boundary Sobolev spaces and Poincaré on bounded open Euclidean domains. Boundary zero is closure of test functions. These foundations need interface integration, not redevelopment. |
| W2 | `TauCeti.Wkp0.extendByZeroₗᵢ`, `TauCeti.Wkp0.value_extendByZeroₗᵢ`, `TauCeti.Wkp.lowerOrderL`, `TauCeti.Wkp.norm_lowerOrder_le`, `TauCeti.Wkp0.denseRange_ofTestFunctionₗ` | `T/Analysis/Sobolev/Wkp/Extension.lean:112,133`, `Wkp/Basic.lean:175,407`, `Wkp/Zero.lean:408`; zero extension at all orders and full-jet Sobolev inclusion. Not automatically an equivalence with a Laplacian-only or Fourier norm. |
| W3 | `TauCeti.W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero`, `TauCeti.W1p.extendByZeroₗᵢ_mem_w1pSubmodule_iff_halfSpaceTrace_eq_zero`, `TauCeti.W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient_one`, `TauCeti.W1p.normalEpigraphTrace`, `TauCeti.W1p.mem_w1p0Submodule_iff_normalEpigraphTrace_eq_zero` | `T/Analysis/Sobolev/Trace/Kernel.lean:186`, `Trace/IntegrationByParts.lean:497,385`, `Trace/Epigraph/Basic.lean:269,291`. Half-space integration by parts includes W¹,¹; the displayed graph trace is H¹→L². These do not furnish global smooth-domain W¹,¹/BV normal traces, higher-order C²-domain traces or mixed-boundary traction. |
| W4 | `TauCeti.W1p.posPartAbove_mem_w1p0Submodule`, `TauCeti.W1p.continuous_posPartAbove`, `TauCeti.W1p.gradient_posPartAbove_ae`, `TauCeti.W1p.hasWeakFDerivOn_comp`, `TauCeti.W1p.isCompactOperator_valueL_restrictL` | `T/Analysis/Sobolev/W1p/Truncation.lean:191,126`, `W1p/ChainRule.lean:936,375`, `W1p/LocalCompactness.lean:111`; finite-exponent truncation and local compactness of values. Does not give strong gradient convergence or preserve nonzero boundary data without assembly. |
| W5 | `TauCeti.W1p.normedBumpL`, `TauCeti.W1p.gradient_normedBumpL`, `TauCeti.W1p.tendsto_normedBumpL` | `T/Analysis/Sobolev/W1p/Mollification.lean:87,129,146`; whole-space smoothing. Cutoffs can break exact gradient constraints and nonzero boundary data. |
| W6 | `AnalysisBase.Sobolev.half_line_sobolev_decay`, `AnalysisBase.Sobolev.interval_sobolev_product_rule`, `AnalysisBase.Sobolev.interval_sobolev_continuous_representative`, `TauCeti.HasWeakLineDerivOn.integral_deriv_smul_eq_sub` | `A/Sobolev/IntervalEmbedding.lean:1026`, `IntervalCalculus.lean:335`, `IntervalWeakDerivative.lean:416`; `T/Analysis/Sobolev/WeakDeriv/Interval.lean:268`. Decay assumes the function and first derivative in the same finite-exponent Lp; it is not decay from just an L² function and locally L¹ second derivative. |
| W7 | `TemperedDistribution.MemSobolev.mono`, `TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier`, `TauCeti.hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq` | `M/Analysis/Distribution/Sobolev.lean:302,222`, `T/Analysis/Sobolev/WeakDeriv/TemperedDistribution.lean:109`; Fourier/Bessel Sobolev inclusion and a real-derivative/complex-distribution bridge. Full equivalence with real Wkp norms remains to be established if used. |
| B1 | `AnalysisBase.BoundedVariation.bv_local_compactness`, `AnalysisBase.BoundedVariation.bv_box_compactness`, `AnalysisBase.BoundedVariation.variation_lowerSemicontinuous`, `AnalysisBase.BoundedVariation.smooth_l1_approximation` | `A/BoundedVariation/BoxCompactness.lean:892,1373`, `VariationDensity.lean:87,187`; local open-set/global box compactness. Smooth L¹ approximation explicitly does not assert convergence of variation or area energy. |
| B2 | `MeasureTheory.SignedMeasure.totalVariation`, `AnalysisBase.FunctionalAnalysis.signed_riesz_representation`, `AnalysisBase.FunctionalAnalysis.signed_riesz_norm`, `AnalysisBase.BoundedVariation.memBV_iff_gradient`, `AnalysisBase.BoundedVariation.gradient_unique_mass` | `M/MeasureTheory/VectorMeasure/Decomposition/Jordan.lean:460`; `A/FunctionalAnalysis/SignedRiesz.lean:290,86`, `A/BoundedVariation/DerivativeInterface.lean:830,838`; measure/first-derivative tools, not the specific Laplacian support identity. Signed Riesz here is on compact metric spaces. |
| K1 | `AnalysisBase.Lp.exists_subseq_weakStar_tendsto_Linfty`, `AnalysisBase.FunctionalAnalysis.Lp_tendsto_of_weakly_tendsto_of_norm_tendsto`, `AnalysisBase.FunctionalAnalysis.tendsto_of_weakly_tendsto_of_norm_le` | `A/Lp/LinftyWeakStar.lean:31`, `A/FunctionalAnalysis/RadonRiesz.lean:94,33`; weak-* extraction uses scalar sigma-finite/countably generated setup; vector/product extraction needs assembly. The Lp Radon–Riesz theorem is scalar, 1 < p < ∞. The last theorem works in real uniformly convex spaces, including Hilbert spaces, once weak convergence and the eventual norm upper bound are proved; use it for vector L²/Hilbert products. |
| K2 | `AnalysisBase.Lp.reflexive_lp`, `AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive` | `A/Lp/Reflexive.lean:42`, `A/FunctionalAnalysis/ReflexiveGeneral.lean:381`; scalar real Lp reflexivity on finite measure spaces for 1 < p < ∞, then extraction from a bounded sequence in a reflexive space without a separability assumption. Useful for V7's scalar finite-exponent dual component; endpoint exponents need different arguments. |
| H1 | `AnalysisBase.FunctionalAnalysis.hilbert_uniformConvexSpace_and_reflexive`, `AnalysisBase.FunctionalAnalysis.projection_convex_nonexpansive`, `AnalysisBase.FunctionalAnalysis.lax_milgram_energy_minimizer`; `exists_norm_eq_iInf_of_complete_convex`, `norm_eq_iInf_iff_real_inner_le_zero` | `A/FunctionalAnalysis/HilbertProjection.lean:35,44,75`; `M/Analysis/InnerProductSpace/Projection/Minimal.lean:37,142`; Hilbert reflexivity, minimizers and projections. No application-specific coercivity supplied. |
| P1 | `TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball`, `TauCeti.PDE.isWeakSolutionDirichlet_one_zero_zero_iff`, `AnalysisBase.Monotone.existsUnique_stampacchia`, `IsCoercive.continuousLinearEquivOfBilin` | `T/Analysis/PDE/DirichletProblem.lean:631,515`; `A/Monotone/Stampacchia.lean:73`; `M/Analysis/InnerProductSpace/LaxMilgram.lean:105`. Bounded-domain weak Poisson existence with L² forcing and abstract bilinear theory; no Stokes pressure recovery. |
| P2 | `AnalysisBase.Monotone.browder_minty_surjective`, `AnalysisBase.Monotone.strictly_monotone_injective`, `AnalysisBase.Monotone.IsMonotoneOperator.pullback`, `AnalysisBase.Monotone.IsHemicontinuousOperator.pullback`, `AnalysisBase.Lp.isMonotoneOperator_dualityMap`, `AnalysisBase.Lp.isCoerciveOperator_dualityMap`, `AnalysisBase.Lp.isHemicontinuousOperator_dualityMap` | `A/Monotone/BrowderMinty.lean:33,78`, `Pullback.lean:23,34`, `A/Lp/DualityMap.lean:166,174,213`; scalar power map and abstract pullback tools. The vector gradient application and its coercivity still need proof. |
| P3 | `TauCeti.HasWeakFDerivOn.integral_inner_gradient_eq_neg_integral_smul_trace`, `AnalysisBase.FunctionalAnalysis.closed_range_theorem` | `T/Analysis/Sobolev/WeakDeriv/Divergence.lean:59`, `A/FunctionalAnalysis/ClosedRange.lean:470`; weakly differentiable vector fields and abstract closed ranges. An Lp flux with distributional divergence alone need not satisfy the first theorem's stronger derivative hypothesis. Neither supplies a PDE inf-sup estimate. |
| P4 | `TauCeti.PDE.existsUnique_isWeakSolutionDirichlet`, `TauCeti.PDE.value_le_of_energyFormH1_le`, `TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL` | `T/Analysis/PDE/DirichletProblem.lean:321`, `MaximumPrinciple/Weak.lean:196`, `Regularity/Interior.lean:678`; linear elliptic existence/comparison/interior regularity. No nonlinear minimal-surface analyticity or estimates uniform in degenerating ellipticity. |
| P5 | `TauCeti.exists_hasWeakLineDerivOn_gelfandDual`, `TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`, `TauCeti.PDE.ae_eq_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`, `TauCeti.EvolutionSpace.toContinuousMap`, `TauCeti.EvolutionSpace.norm_sq_sub_norm_sq_eq_integral` | `T/Analysis/PDE/Parabolic/Existence.lean:675`, `Parabolic/DirichletProblem.lean:285,427`, `T/Analysis/Sobolev/EvolutionSpace.lean:344,377`; linear variational parabolic existence/uniqueness, pivot-space endpoint traces and energy identity. Boundary-control constraints are not included. |
| P6 | `AnalysisBase.Sobolev.CylinderTraceTheorem.sliceTrace`, `AnalysisBase.Sobolev.CylinderTraceTheorem.sobolev_time_green`, `AnalysisBase.Sobolev.cylinder_rellich_subsequence`, `AnalysisBase.Monotone.weak_vi_of_regularized_weak_vi`, `AnalysisBase.Monotone.exists_strong_vi_of_regularized_strong_vi` | `A/Sobolev/CylinderTraceTheorem.lean:152,501`, `CylinderRellich.lean:1216`, `A/Monotone/VanishingRegularization.lean:76,175`; project cylinders are spatially periodic, unlike the bounded-domain control problem. Limiting VI theorems do not by themselves give strong state/adjoint convergence. |
| A1 | `Real.hasDerivAt_sqrt`, `HasFDerivAt.sqrt`, `hasFDerivAt_integral_of_dominated_of_fderiv_le`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `sqrt_one_add_norm_sq_le`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `ContinuousLinearMap.adjoint` | `M/Analysis/SpecialFunctions/Sqrt.lean`, `M/Analysis/Calculus/ParametricIntegral.lean`, `M/Analysis/SpecialFunctions/JapaneseBracket.lean`, `M/MeasureTheory/Integral/DominatedConvergence.lean`, `M/Analysis/InnerProductSpace/Adjoint.lean`; calculus, growth, limits and Hilbert adjoints. Domination and nonvanishing denominators remain application obligations. |

## Chapter IV packets

### D1 — Integral conjugacy and Sobolev duality (2 statements)

Setting: general sigma-finite measures for the reusable integral theorem; restricted
Lebesgue measure on bounded open Ω in real Euclidean space for the Sobolev theorem,
with the book's exponent, admissibility and boundary assumptions. Prerequisites:
C0–C3, I1–I4, L1; integrate W1 and construct the gradient/value operator before the
second row. Difficulty: **hard** overall because the PDE adjoint and qualification
are not automatic. MFG: **direct-map** for both rows, `GomesRicciardi2026`.

| Book label | Statement in words | Existing support; remaining work |
|---|---|---|
| Proposition IV.1.2 (p.78) | Conjugation of the Lα integral functional equals integration of the pointwise conjugate on Lα′. | **Source present for pairing functionals:** I1 explicitly targets this proposition. Derive its integrability assumptions from the book's growth conditions; use L1 to assemble finite-vector full-dual representation if required. **Easy** specialization, **medium** full-dual bridge. |
| Proposition IV.5.1 (p.115) | General convex Sobolev integral problems have zero gap, dual attainment and pointwise Euler–Lagrange extremality. | **New assembly:** I1–I4 and W1. Need exact source energy/space, bounded gradient/value operator, divergence adjoint, continuity qualification, and localization of integral subgradients. **Hard:** abstract duality does not identify the PDE constraints. |

### D2 — Dirichlet, p-Laplacian and Stokes models (3 statements)

Setting: bounded Euclidean domains; scalar H¹₀ and W¹,α₀, vector H¹₀ for Stokes,
with the book's domain and forcing assumptions. Prerequisites: D1, W1, P1–P3.
Difficulty: **hard** overall, particularly vector nonlinear fluxes and pressure
recovery. MFG: **shared-analysis** for the elliptic models; p-Laplacian regularization
is named in `GomesUcer2026` but not certified as this exact boundary problem. No
specific registered Stokes use was found.

| Book label | Statement in words | Existing support; remaining work |
|---|---|---|
| Proposition IV.2.1 (p.80) | Linear Dirichlet primal/dual existence and uniqueness, zero gap, and dual flux equal to minus the primal gradient. | **Partial:** P1 already gives primal weak existence for L² forcing, W1 Poincaré, I1–I3 quadratic duality. Need the full source forcing class, divergence dual space and combined flux/optimality statement. **Medium.** |
| Proposition IV.2.2 (p.82) | Nonlinear p-Laplacian Dirichlet primal/dual attainment, uniqueness, zero gap and extremality. | **New assembly:** C2, I1–I3, W1, P2. Need vector power-law continuity/monotonicity or direct energy minimization on W1p0, strict convexity, adjoint and pointwise constitutive law. **Hard.** |
| Proposition IV.2.3 (p.87) | Stokes primal/dual attainment, velocity uniqueness, zero gap, extremality and pressure multiplier recovery. | **New:** P1 componentwise and P3 give starting tools. Need divergence-free Sobolev space, divergence surjectivity/inf-sup, pressure quotient/normalization and stress duality. **Hard:** the abstract closed-range theorem does not prove the missing inf-sup estimate. |

### D3 — Bingham constitutive law and flux duality (2 statements)

Setting: the source's bounded Euclidean Ω, scalar H¹₀ and L² vector fluxes.
Prerequisites: D1 and the scalar gradient/adjoint work in D2, W1, I1–I4.
Difficulty: **medium**: energy existence tools are present; the constitutive conjugate
and distributional flux identification need assembly. MFG: **book-only** for both.

| Book label | Statement in words | Existing support; remaining work |
|---|---|---|
| Proposition IV.3.1 (p.90) | Bingham/Mossolov energy has unique primal minimizer, attained dual value, zero gap and extremality. | **New assembly:** C2, I1–I3, W1. Compute the norm-plus-quadratic conjugate, establish coercivity/qualification, and package the exact constitutive law. |
| Proposition IV.3.2 (p.92) | Express that dual by a divergence constraint and characterize optimizers pointwise. | **New assembly:** previous row, I2, P3. Extend integration by parts to fluxes with only the stated Lp/divergence regularity, use test-function density, and localize vanishing integral Fenchel gap. |

### D4 — Higher Sobolev order and bounded-domain filtering (5 statements)

Setting: open Ω in real Euclidean space, H²₀(Ω), whole-space H²; C² boundary where
the reverse characterization requires it. Prerequisites: D1, W2–W3, W7. Internal
order is the three lemmas followed by the two propositions. Difficulty: **hard**
because higher-order boundary characterization and adjoints are missing. MFG:
**book-only** for the applications; zero extension/inclusion are reusable analysis.

| Book label | Statement in words | Existing support; remaining work |
|---|---|---|
| Lemma IV.3.1 (p.93) | Zero extension sends H²₀(Ω) into H² of the whole space. | **Upstream source present:** W2 gives the isometric extension at order 2 and exponent 2, plus value identity. **Easy:** interface and source-convention identification. |
| Lemma IV.3.2 (p.94) | Continuous whole-space H²→H¹ inclusion, stated through Fourier analysis. | **Partial/convention-sensitive:** W2 has full-jet inclusion; W7 has Bessel-order monotonicity. If the source uses an L² Laplacian definition, prove its norm equivalence rather than replacing it with a tautological jet inclusion. **Medium** pending that check. |
| Lemma IV.3.3 (p.94) | H²₀ on a C² domain is characterized by H¹₀ membership and H² regularity of zero extension. | **Partial:** W2 gives the forward implication; W3 has first-order half-space trace tools. Need higher-order reverse approximation, boundary flattening and patching. **Hard.** |
| Proposition IV.3.3 (p.93) | The fourth-order Berkovitz–Pollard filtering energy has a unique minimizer. | **New:** C2, I2 and preceding lemmas. Specify its energy, data and boundary conditions, prove coercivity in the actual source norm and strict convexity. **Hard.** |
| Proposition IV.3.4 (p.98) | Filtering problem (I) has unique primal/dual optima, zero gap and extremality. | **New:** previous row, I1–I3. Identify the second-derivative/Laplacian adjoint with boundary terms and prove dual coercivity/uniqueness. **Hard.** |

### D5 — Filtering on the half-line (3 statements)

Setting: the actual half-line (0,∞), with the source's endpoint, local regularity and
global integrability assumptions. Prerequisites: D1, the one-dimensional higher-order
operator setup from D4, W6. Difficulty: **hard** for all three; the available decay
theorem assumes more first-derivative integrability than the inventory states.
MFG: **book-only** for these exact problems.

| Book label | Statement in words | Existing support; remaining work |
|---|---|---|
| Lemma IV.3.4 (p.100) | Half-line integration by parts and boundary limits for the source class with u in L² and second derivative locally in L¹. | **Partial tools:** W6. Recover every additional standing assumption; prove the first-derivative estimates and limiting boundary pairings rather than infer decay from the abbreviated hypotheses alone. |
| Lemma IV.3.5 (p.103) | Compute the conjugate composed with the half-line second-derivative adjoint under boundary constraints. | **New:** preceding lemma, I3 indicator/affine algebra. Need operator domains, annihilators, traces and integrability of the boundary pairings. |
| Proposition IV.3.5 (p.104) | Filtering problem (II) has unique primal/dual optima, zero gap and extremality. | **New:** preceding lemmas, I1–I2, C2. Supply the source's unbounded-domain existence/coercivity argument and qualification; bounded-domain Poincaré cannot be transferred without proof. |

### D6 — Exact gradient constraints and measure duals (2 statements)

Setting: bounded Euclidean Ω with the source's geometry, H¹₀ torsion constraint,
distributional Laplacian and finite Radon measures. Prerequisites: D1, W1, W5, B2.
Difficulty: **hard**, with a source-contract check before proving either row.
MFG: **shared-analysis** for constrained approximation and measure pairings (the
registered `GomesUcer2026` solution lies in L¹×BV); neither exact ET lemma is a
documented paper dependency.

| Book label | Statement in words | Existing support; remaining work |
|---|---|---|
| Lemma IV.4.2 (p.112) | Approximate the torsion constraint set by compactly supported smooth functions preserving the sharp gradient bound. | **New:** W1 supplies ordinary density, W5 smoothing. Need a domain-compatible construction preserving both support and the exact bound; arbitrary cutoff multiplication may violate it. |
| Lemma IV.4.1 (p.112) | The source conjugate equals total variation of the Laplacian measure, and infinity otherwise. | **New / source unresolved:** I3, B2 and preceding density are tools. Recover the exact functional and dual pairing before formulating: the inventory's “gradient-constrained” wording alone does not determine a total-variation support formula. A constraint on values and a constraint on gradients have different support functions. Need Laplacian-measure representation and the actual support identity. This is an uncertainty, not a refutation. |

## Chapter V packets

All 32 inventory rows below retain target-specific gaps. Focused searches found no
complete minimal-surface existence/analyticity, mean-curvature barrier, or relaxed
area boundary-duality theorem in the inspected project, Mathlib Analysis or TauCeti
Analysis/PDE files. W1–W5, B1–B2 and P4 are substantial reusable foundations, however.
In particular, L¹ is not reflexive: C2's reflexive direct method cannot be used to
assert attainment of an arbitrary linear-growth primal problem.

### V1 — Area conjugacy and approximate optimality (3 statements)

Setting: bounded Euclidean Ω, scalar W¹,¹₀ displacement after subtracting a prescribed
Sobolev extension, L¹ vector gradients and L∞ dual fields. State the approximate
optimality lemma on real Banach spaces for reuse. Prerequisites: D1, I1–I4, A1, W1;
prove integrability of the prescribed extension and the continuous gradient operator.
Difficulty: **medium** for conjugate/gap algebra, **hard** for the complete boundary
duality application. MFG: **shared-analysis** with the `GomesRicciardi2026` duality
route; no exact Chapter V use is recorded.

| Book label | Statement in words | Existing support; remaining work |
|---|---|---|
| Lemma V.1.1 (p.118) | Compute the conjugate of the shifted-gradient area integral. | **New assembly:** I1, I3, A1. Compute the finite-dimensional area conjugate, its closed-unit-ball domain and affine shift, then verify L¹–L∞ integral hypotheses. **Medium.** |
| Proposition V.1.1 (p.120) | Minimal-surface primal and dual have zero gap, attained unique dual optimum and extremality relations. | **New:** preceding conjugate, I2, W1. Identify annihilator/divergence constraints, prove continuity qualification and strict concavity of the dual integrand. This does not imply classical primal boundary attainment. **Hard.** |
| Proposition V.1.2 (p.121) | A minimizing sequence with an exact dual optimum satisfies epsilon-subgradient extremality with epsilon tending to zero. | **New assembly:** I2–I4 give exact certificates and Fenchel gap. Define the finite approximate gaps and distribute them into epsilon-subgradient inequalities. `AnalysisBase.Convex.brondsted_rockafellar` in `A/Convex/BrondstedRockafellar.lean` uses an epsilon-subgradient inequality but is not this sequence theorem. **Medium.** |

### V2 — Bounded minimizing sequences and interior estimates (3 statements)

Setting: bounded Euclidean Ω with the book's boundary/data assumptions, and compact
balls in its interior. Prerequisites: V1, W4–W5, I4, A1, P4; **new prerequisite**:
existence of nonlinear elliptically regularized minimizers. Difficulty: **hard**,
dominated by estimates uniform in the regularization. MFG: **shared-analysis** for
truncation/regularity methods; the registered regularity papers have different
Hamiltonians, so no transfer of these bounds is established.

| Book label | Statement in words | Existing support; remaining work |
|---|---|---|
| Lemma V.1.2 (p.122) | Choose continuous minimizing sequences uniformly bounded in L∞ and W¹,¹. | **New:** W4 truncation, W5 smoothing, I4 l.s.c. Need two-sided truncation preserving nonzero trace, area-compatible smoothing and uniform estimates. B1's smooth L¹ approximation alone does not control area. **Hard.** |
| Lemma V.1.3 (p.123) | Regularized minimizers have uniform local gradient and oscillation bounds. | **New:** W4 and A1 are tools; P4 covers only linear equations. Prove the nonlinear minimal-surface gradient estimate with constants independent of regularization. **Hard.** |
| Lemma V.1.4 (p.124) | The unique dual field stays a positive distance inside the unit ball on compact interior subsets. | **New assembly:** V1 extremality and preceding gradient bound, A1. Establish normalized-gradient identity and quantitative separation on each compact subset. **Medium after V.1.3.** |

### V3 — Generalized analytic solution and convergence (3 statements)

Setting: bounded connected Euclidean Ω, local Sobolev spaces and normalization modulo
constants; real analyticity on Ω. Prerequisites: V1–V2, W4, B1. Difficulty: **hard**,
requiring potential reconstruction and nonlinear analytic regularity beyond P4.
MFG: **book-only** for the analytic minimal-surface equation; compactness is shared
analysis useful for weak-solution papers.

| Book label | Statement in words | Existing support; remaining work |
|---|---|---|
| Lemma V.1.5 (p.125) | Recover a bounded analytic solution whose gradient is minus the dual field divided by the square root of one minus its squared norm. | **New:** V2 supplies a nonzero denominator; W4/A1 help with limits. Need a distributional potential, nonlinear Euler equation and analytic regularity. **Hard.** |
| Lemma V.1.6 (p.127) | Every minimizing sequence converges modulo constants in L¹ and locally in W¹,¹. | **New:** W4/B1 provide value compactness, V1 supplies gaps. Need global normalization, strong gradient convergence from area-gap control, and uniqueness to upgrade subsequences to every sequence. **Hard.** |
| Theorem V.2.1 (p.127) | A generalized minimal-surface Dirichlet solution exists, is analytic, and is unique modulo constants. | **New assembly:** preceding two lemmas and V1 dual uniqueness. Specify the source's generalized-solution definition and normalization exactly. **Medium after the lemmas.** |

### V4 — Curvature barriers and boundary attainment (4 statements)

Setting: bounded Euclidean C² domains; designated C³ boundary portions where required;
classical normals and mean curvature. Prerequisites: V3; **new prerequisites**:
nonlinear comparison and boundary geometry/defining functions. W3 provides limited
chart/trace tools and P4 only linear comparison. Difficulty: **hard** for all four.
MFG: **book-only** for mean-curvature-specific results; the boundary infrastructure
could be reused for boundary MFG.

| Book label | Statement in words | Existing support; remaining work |
|---|---|---|
| Lemma V.2.1 (p.131) | Construct local upper and lower barriers at nonnegatively curved C³ boundary points. | **New:** A1 calculus and W3 charts are starting tools. Need signed-distance/curvature estimates, explicit nonlinear barriers and nonlinear comparison. |
| Proposition V.2.1 (p.130) | The generalized solution attains the data on a C² boundary of nonnegative mean curvature. | **New:** V3 and barrier/comparison framework. The C² case needs its own argument or justified approximation; the preceding C³ lemma alone does not prove it. |
| Theorem V.2.2 (p.130) | Attain boundary data on a mean-convex C³ open boundary portion, with uniqueness. | **New:** V3, preceding barriers, W3. Localize comparison and pass the generalized-solution limit to the designated portion. |
| Proposition V.2.2 (p.133) | Establish uniqueness and boundary attainment at boundary points with finite gradient limsup. | **New:** V3 and A1. Need the gradient-bound-to-boundary-limit argument and nonlinear comparison without a curvature assumption. |

### V5 — Boundary flux and relaxed area (6 statements)

Setting: bounded smooth Euclidean Ω, W¹,¹/BV trace and boundary Hausdorff measure,
bounded divergence-constrained dual fields and weak normal traces. Prerequisites:
V1, V3–V4, W3, B1–B2; **new prerequisites**: global W¹,¹/BV trace and rough-field
Gauss–Green on the actual domain. Difficulty: **hard** overall. MFG:
**shared-analysis**, with concrete registry evidence for the infrastructure:
`AlmadehBakaryanGomesUcer2026` lists BV traces/Gauss–Green in Theorem 3.5 and Definition
3.6, and boundary terms under BV convergence in Lemma 3.8. This does not make its MFG problem a
minimal-surface problem or establish use of these exact six ET results.

| Book label | Statement in words | Existing support; remaining work |
|---|---|---|
| Proposition V.2.3 (p.134) | Where boundary data fail to be attained, the normal dual flux saturates at the appropriate sign, ±1. | **New:** I2, W3 and V3. Need rough normal traces, global Gauss–Green and complementary slackness on mismatch sets. **Hard.** |
| Lemma V.2.2 (p.137) | Compute the conjugate of the boundary-trace/gradient contribution in the relaxed formulation. | **New:** I3 and W3. Build the global W¹,¹ trace operator, its adjoint constraints and normal-flux identification; graph H¹ traces are insufficient. **Hard.** |
| Lemma V.2.3 (p.137) | Compute the conjugate of interior area plus the boundary L¹ penalty. | **New assembly:** I1, I3 and V1. Define the product pairing and compute the absolute-value boundary conjugate with the area conjugate. **Medium after trace setup.** |
| Lemma V.2.4 (p.138) | The classical and boundary-penalized problems have the same dual. | **New assembly:** previous two lemmas and I2. Identify feasible fields and signs of every boundary term. **Medium.** |
| Proposition V.2.4 (p.139) | Classical and relaxed problems have equal infima and corresponding generalized solutions. | **New:** preceding dual identities, I2, B1. Need boundary-compatible area recovery, not merely L¹ smoothing. **Hard.** |
| Corollary V.2.1 (p.140) | The relaxed solution has u ≤ φ on Γ₊, u ≥ φ on Γ₋, and u = φ on Γ₀. | **New assembly:** preceding proposition, flux saturation and I2. Recover the exact boundary partition and signs from the source; do not equate Γ₀ with zero flux without justification. Define measurable portions and derive complementarity. **Medium.** |

### V6 — General linear-growth integrands and viscosity estimates (4 statements)

Setting: bounded Euclidean Ω, scalar W¹,¹ states with the additional Lα value
integrability required by the source's mixed-growth energy, and compact interior sets.
Retain the exact structural ellipticity/growth assumptions; W¹,¹ alone does not imply
arbitrary Lα integrability.
Prerequisites: V1, D1, I1–I4, W4, A1, P4; **new prerequisite**: nonlinear regularized
existence for these general integrands. Difficulty: **hard** for all four.
MFG: **shared-analysis** in regularization strategy, but no exact registered use.

| Book label | Statement in words | Existing support; remaining work |
|---|---|---|
| Proposition V.3.1 (p.145) | General minimal-surface-type energies have zero gap, dual attainment and pointwise extremality. | **New:** I1–I4. Recover full structural assumptions, define the mixed value/gradient operator and identify its concrete dual constraints. |
| Lemma V.3.1 (p.149) | Viscosity solutions form a minimizing sequence as the parameter vanishes. | **New:** I4 and preceding duality. Construct regularized minimizers and comparison/recovery competitors, then prove the error tends to zero. |
| Lemma V.3.2 (p.150) | Those solutions have uniform L∞ and W¹,¹ bounds. | **New:** W4 and I4. Establish testing/truncation estimates independent of viscosity under the source's coercivity and boundary assumptions. |
| Lemma V.3.3 (p.151) | They have local uniform gradient and H² estimates. | **New:** A1 and P4 may support linearized steps. Need nonlinear differentiated estimates with constants independent of viscosity; generic linear regularity is insufficient. |

### V7 — Boundary-data approximation and general existence (6 statements)

Setting: bounded Euclidean Ω, source boundary data approximated by smooth data,
dual product Lα′×L∞ and local Lipschitz primal states. Prerequisites: V6 and the
comparison/limit framework of V3–V4, W4, B1, K1–K2, C6–C7. Difficulty: **hard** overall.
MFG: **shared-analysis** for product compactness and BV limits, including the ranking
planning and weak-solution registries; the exact surface theorem remains book-specific.

| Book label | Statement in words | Existing support; remaining work |
|---|---|---|
| Lemma V.3.4 (p.156) | Dual solutions for smoothed boundary data have uniform Lα′×L∞ bounds. | **New:** V6 and I1 give dual framework. Prove quantitative growth/coercivity estimates uniform in the approximated data. **Hard.** |
| Lemma V.3.5 (p.157) | These dual solutions converge to the unique dual optimum in the appropriate weak/weak-* topologies. | **New assembly:** K1–K2, C6–C7 after bounds. Use finite-exponent reflexivity when 1 < α′ < ∞, assemble finite-vector/product extraction, prove constraint closure and optimality, then use uniqueness for full-sequence convergence. Check the finite-exponent component's intended topology. **Medium.** |
| Lemma V.3.6 (p.157) | Generalized primal approximants have uniform global L∞/W¹,¹ and local W¹,∞ bounds. | **New:** W4 and V6 estimates. Prove constants remain uniform under smoothing of boundary data. **Hard.** |
| Lemma V.3.7 (p.157) | The approximants converge to a generalized solution with the required properties. | **New:** W4, B1, I4 and preceding bounds. Identify strong gradients and pass boundary/extremality conditions to the limit. **Hard.** |
| Theorem V.3.1 (p.147) | Obtain a unique dual solution and a bounded locally Lipschitz generalized primal solution. | **New assembly:** preceding lemmas and V6. Package the exact structural assumptions and generalized-solution definition. **Medium after prerequisites.** |
| Proposition V.3.2 (p.148) | General integrands give uniqueness and boundary attainment at finite-gradient points. | **New:** preceding theorem and the V4 approach. Establish comparison and boundary limits for this operator; do not import minimal-area-specific estimates without proof. **Hard.** |

### V8 — Neumann and fourth-order variants (3 statements)

Setting: bounded C² Euclidean Ω with explicit compatibility and quotient by constants
for Neumann; the source's concrete fourth-order spaces/boundary data for the final
row. Prerequisites: V5–V7, D4 for the fourth-order operator. Difficulty: **hard** for
all three. MFG: **shared-analysis** for Neumann trace/compatibility with
`GomesRicciardi2026`; **book-only** for the fourth-order surface equation.

| Book label | Statement in words | Existing support; remaining work |
|---|---|---|
| Proposition V.4.2 (p.163) | Neumann primal/dual equality, unique dual optimum and extremality. | **New:** I1–I4, W3. Define the trace functional and compatibility, quotient formulation, dual flux constraints and coercivity modulo constants. |
| Proposition V.4.1 (p.159) | A bounded globally Lipschitz Neumann solution exists and is unique modulo constants. | **New:** preceding duality, V7, W4. Prove global boundary gradient estimates and source-domain Poincaré/normalization; local Dirichlet estimates do not give this. |
| Proposition V.4.3 (p.164) | The fourth-order model has duality, a unique harmonic dual and an analytic generalized primal. | **New:** I1–I4 and D4. Identify the second-order adjoint, prove harmonic-dual characterization and nonlinear analytic reconstruction with its boundary conditions. |

## Chapter VII packets

Additional algorithm assets, already present in project source:

| ID | Full declarations | Source and limitation |
|---|---|---|
| U1 | `AnalysisBase.Convex.strictConvexOn_lsc_coercive_of_strongly_monotone_deriv`, `AnalysisBase.Convex.uzawa_tendsto`, `AnalysisBase.Convex.norm_id_sub_smul_lt_one_of_symmetric_coercive`, `AnalysisBase.Convex.arrow_hurwicz_tendsto` | `A/Convex/Uzawa.lean:191,365,489,617`. Strong convexity/coercivity and primal convergence results. Both algorithms assume a saddle and already-defined iterates; Arrow–Hurwicz is quadratic in the primal variable with linear coupling and concludes primal convergence. |
| U2 | `AnalysisBase.Convex.projected_gradient_descent_step`, `AnalysisBase.Convex.projected_gradient_minimizing_sequence` | `A/Convex/ProjectedGradient.lean:188,240`; Hilbert-space derivatives/Hessian bound and projection hypotheses. Objective convergence needs positive lower/upper step bounds and the additional strict bound c₁c₃ < 2. |

### N1 — Strong convexity, saddles and primal algorithms (4 statements)

Setting: real Hilbert spaces for the algorithms, retaining the existing normed-space
generality of the first lemma. Prerequisites: F2, F4–F5, C2, H1, U1. Difficulty:
**medium**: substantial proofs exist, but saddle existence, iteration construction
and source correspondence remain distinct. MFG: **shared-analysis** optimization
tools only; no registered paper dependency on Uzawa/Arrow–Hurwicz was found.

| Book label | Statement in words | Existing support; remaining work |
|---|---|---|
| Lemma VII.1.1 (p.187) | A strongly monotone derivative gives a quadratic convexity estimate, l.s.c. and coercivity. | **Source present:** U1's `AnalysisBase.Convex.strictConvexOn_lsc_coercive_of_strongly_monotone_deriv` exports all these conclusions. **Easy** correspondence; no new proof needed in that setting. |
| Lemma VII.1.2 (p.188) | The chapter's hypotheses give a saddle with a unique primal component. | **Partial:** U1, F4–F5, H1 and `AnalysisBase.Convex.subsingleton_saddlePointFst_of_strictConvexOn` give the pieces. Assemble Hilbert dual identification and saddle/uniqueness. **Medium; source check:** inventory says Slater cone constraints, while `Uzawa.lean` describes a bounded multiplier-set hypothesis for the original lemma. Keep these formulations separate until the scan is checked. |
| Proposition VII.1.1 (p.189) | Uzawa primal iterates converge strongly to the primal optimum. | **Source present conditional on saddle/iterates:** `AnalysisBase.Convex.uzawa_tendsto`. Use the preceding row plus C2/H1 for minimization and projection existence; retain Lipschitz and step-size assumptions. **Medium** complete application assembly. |
| Proposition VII.1.2 (p.192) | Arrow–Hurwicz converges for the chapter's quadratic model. | **Partial relative to inventory:** `AnalysisBase.Convex.arrow_hurwicz_tendsto` and its U1 contraction bound cover quadratic primal/linear coupling and primal strong convergence. The CSV's general “primal-dual strongly convex-concave” wording is broader; dual convergence and general nonlinear convergence are not proved by these declarations. **Medium** correspondence; **hard** if the broader claim is confirmed and required. |

`Uzawa.lean` reports corrections to a squared-distance Lipschitz condition and a
missing factor one-half in the quadratic energy. These are source-reported issues,
not new checks against the book. Future contract changes must handle their reasons
explicitly; this plan does not modify a contract or record a fidelity pass.

### N2 — Gradient-constrained energy and square-root dual (4 statements)

Setting: the source's bounded Ω in ℝ², H¹₀ and L² vector fields, restricted Lebesgue
measure. Retain the precise source coefficient assumptions, including a positive
lower bound if the density is a variable-coefficient square root. Prerequisites:
D1–D2, W1, I1–I4, H1, A1. Difficulty: **hard** overall, especially the concrete
adjoint, qualification and L² differentiation. MFG: **shared-analysis** integral
optimization tools; the particular model has no recorded MFG use.

| Book label | Statement in words | Existing support; remaining work |
|---|---|---|
| Proposition VII.2.1 (p.194) | The negative-square-root energy with a unit-gradient constraint has a unique minimizer. | **New:** C2, I4, W1, H1. Define a genuine extended-valued energy, prove nonempty closed convex constraint, l.s.c., Poincaré coercivity/boundedness and strict convexity. **Medium after the space/energy setup.** |
| Lemma VII.2.1 (p.195) | Compute conjugates of the linear/gradient contribution and constrained density. | **New:** I1, I3, W1. Compute pointwise conjugate and endpoint values, then identify the gradient adjoint as the appropriate divergence constraint. **Hard.** |
| Proposition VII.2.2 (p.196) | Primal and dual have the same finite optimal value. | **New:** I2 and preceding two rows. Prove the source's actual qualification or approximation argument. Zero gradient being pointwise feasible does not put the pointwise constraint in the interior of an L² set. **Hard.** |
| Lemma VII.2.2 (p.201) | The dual square-root integral is twice Gâteaux differentiable on L² with a uniform Hessian bound. | **New:** A1 provides growth, dominated differentiation and DCT. Compute the gradient/Hessian and prove operator bounds and domination. Preserve Gâteaux differentiability; twice Fréchet differentiability is a stronger assertion. **Hard.** |

### N3 — Maximizing sequences and projected-gradient recovery (5 statements)

Setting: N2's L² Hilbert space, closed affine divergence constraint and the actual
sign-adjusted dual objective. Prerequisites: N2, U2, H1, I2–I4. Difficulty: **hard**
overall: abstract descent exists, but converting small duality gap into strong
primal-gradient convergence is new. MFG: **shared-analysis** numerical/variational
tools; no exact registered algorithm dependency.

| Book label | Statement in words | Existing support; remaining work |
|---|---|---|
| Proposition VII.2.3 (p.199) | Nonlinear transforms of any dual maximizing sequence converge strongly to the optimal primal gradient. | **New:** I2/I4 give gaps and exact certificates; K1 is only a potential final criterion. Prove a quantitative pointwise Fenchel-gap estimate, integrate it and identify the transformed gradient. **Hard.** |
| Lemma VII.2.3 (p.203) | A projected-gradient step satisfies the second-order descent inequality. | **Partial application:** `AnalysisBase.Convex.projected_gradient_descent_step` exists. Instantiate N2's Hessian bound and affine divergence projection. **Medium.** |
| Lemma VII.2.4 (p.204) | Admissible projected-gradient dual iterates form a maximizing sequence. | **Partial / corrected hypothesis:** `AnalysisBase.Convex.projected_gradient_minimizing_sequence` exists. Identify minimization of the sign-adjusted convex objective with dual maximization; construct feasible projections and retain c₁c₃ < 2. **Medium.** |
| Lemma VII.2.5 (p.206) | Normalized dual-gradient iterates converge strongly to the primal gradient. | **New assembly:** maximizing-sequence result and first row. Identify coefficient, normalization and sign exactly. **Medium after gap estimate.** |
| Proposition VII.2.4 (p.207) | The full dual projected-gradient algorithm recovers the unique primal gradient in L². | **New assembly:** preceding rows and N2 uniqueness. Include initialization, admissible steps and reconstruction, not just convergence of objective values. **Medium after prerequisites.** |

`ProjectedGradient.lean` explicitly requires c₁c₃ < 2 and reports that the book's
displayed positive upper/lower step bounds omit it; its docstring describes an
oscillating constant-field example at step 2√2. This is a reason to compare the full
source assumptions before fixing the contract, not to announce the abbreviated CSV
claim proved or to run a refutation without a Lean proof. A focused text search did
not locate matching ET label/step-size discussion in `docs/SPEC_CHANGES.md`; absence
of that search hit is not a claim that every historical record has been audited.

### N4 — Parabolic control, adjoints and duality (3 statements)

Setting: explicit finite cylinder (0,T)×Ω with bounded Euclidean Ω, the book's spatial
boundary and terminal constraints, and variational evolution spaces based on H¹ or
H¹₀ and L². Prerequisites: D1, W3, P5, I2–I3. Difficulty: **hard** for all three:
linear state existence is available, while the control/boundary operators remain.
MFG: **shared-analysis** parabolic/adjoint tools. The registered
`GomesPimentelSanchezMorgado2015` includes parabolic estimates, but those are not the
same constrained optimal-control theorem; `GomesRicciardi2026` has a different,
first-order boundary system.

| Book label | Statement in words | Existing support; remaining work |
|---|---|---|
| Proposition VII.3.1 (p.208) | The parabolic control problem with nonlinear boundary/terminal constraints has a unique solution. | **New assembly:** P5 gives linear state existence/uniqueness; C2/W1 give minimization tools. Need a bounded control-to-state map, actual nonlinear feasible set, weak closure, coercivity and strict convexity. |
| Lemma VII.3.1 (p.209) | Compute the conjugate at the adjoint of the parabolic state operator. | **New:** P5 endpoint traces/energy, I3 affine conjugation, W3. Construct the backward adjoint and Green identity including spatial and time boundary terms. P6's periodic-cylinder identity is only a comparison, not the desired geometry. |
| Proposition VII.3.2 (p.211) | Obtain zero gap and the state/control/adjoint extremality equations. | **New assembly:** I1–I2 and preceding rows. Verify qualification, identify dual feasible set and localize subgradients into the actual equations. |

### N5 — Regularized parabolic control and strong limits (2 statements)

Setting: N4's bounded-domain cylinder and the same state/control/adjoint spaces.
Prerequisites: N4, P5–P6, K1, I1–I2. Difficulty: **hard** for both: bounds and energy
identification must justify every variable's asserted strong convergence. MFG:
**shared-analysis** for regularization, as in `GomesUcer2026`'s
`prop:regularized-solutions`, without identifying that first-order MFG with ET control.

| Book label | Statement in words | Existing support; remaining work |
|---|---|---|
| Proposition VII.3.3 (p.213) | Epsilon-regularized control problems have unique primal/dual solutions, zero gap and extremality. | **New:** N4, C2, P5, I1–I2. Encode the exact regularization, prove qualification/coercivity and uniform estimates. |
| Proposition VII.3.4 (p.214) | Optimal values and primal/dual solutions converge strongly to their unregularized counterparts. | **New:** P6 supplies a limiting-VI pattern, K1 a weak-plus-norm criterion, P5 energy identities. Prove compactness, limit identification, value and norm convergence; none follows from the VI passage theorem alone. |

### N6 — Bilateral contact and Signorini elasticity (4 statements)

Setting: bounded Euclidean domain with the source's boundary partition, vector
Sobolev displacements, symmetric strains/stresses and actual boundary normals.
Prerequisites: D1, W3, I1–I3, C2, H1; **new prerequisites**: Korn coercivity,
mixed-boundary traction/Green identity and contact cone. Difficulty: **hard** for
all four; no suitable complete Korn/contact theorem was located in the searched
project, Mathlib Analysis/MeasureTheory or TauCeti Analysis sources. MFG:
**book-only** for elasticity; lowest MFG priority among these packets.

| Book label | Statement in words | Existing support; remaining work |
|---|---|---|
| Lemma VII.4.1 (p.219) | Compute the work-functional conjugate at the symmetric-gradient adjoint under bilateral frictionless contact. | **New:** I3 affine conjugacy, A1 adjoints, W3. Construct strain space, stress divergence, normal traction and mixed-boundary Green formula, then identify admissibility. |
| Proposition VII.4.1 (p.220) | Bilateral contact has a unique displacement, attained stress dual, zero gap and constitutive relation. | **New:** C2, I1–I2, H1 and preceding lemma. Prove Korn coercivity, growth/convexity and qualification on the constrained space. Quadratic Lax–Milgram is only a specialization. |
| Lemma VII.4.2 (p.222) | Compute the corresponding conjugate for unilateral Signorini contact. | **New:** bilateral infrastructure, I3, C5, W3. Prove the nonpenetration set is a closed convex cone and identify its polar, traction signs and complementarity. |
| Proposition VII.4.2 (p.223) | Nonlinear Signorini contact has unique displacement, dual stress attainment, zero gap and extremality. | **New:** preceding rows, C2, I1–I2. Prove nonlinear energy coercivity/strict convexity, valid cone qualification and constitutive/complementary slackness identities. |

## Scheduling and completion criteria

The displayed order is a topological order of the proposed packet dependencies;
independent branches need not wait for unrelated book chapters. The 28 packets have
sizes 2–6 and cover 98 inventory rows exactly once:

| Family | Packet sizes | Total |
|---|---|---:|
| F1–F8 | 2, 4, 4, 6, 3, 4, 2, 2 | 27 |
| D1–D6 | 2, 3, 2, 5, 3, 2 | 17 |
| V1–V8 | 3, 3, 3, 4, 6, 4, 6, 3 | 32 |
| N1–N6 | 4, 4, 5, 3, 2, 4 | 22 |

Before dispatching proof work, reconcile the source-present rows against their
existing notes/challenges/reviews in a separately authorized task. This plan changes
none of their statuses. Resolve the scan-dependent statements before fixing new
contracts, especially III.6.1, VI.2.4, IV.3.2–IV.3.4, IV.4.1, VII.1.2 and VII.2.4
(including whether a label denotes a lemma or a proposition).

For MFG value, first integrate the applicable W1/W3 interfaces and complete D1's two
direct-map results. D2's p-Laplacian assembly, global trace/normal-flux prerequisites
shared with V5, and N4's evolution-space interfaces are the next plausible shared
work, subject to the actual paper contracts. Full minimal-surface analytic regularity,
curvature barriers, fourth-order filtering and elasticity are substantial book-coverage
projects and should not delay an MFG result which needs only their simpler prerequisites.
N1 can proceed independently once its abstract saddle prerequisites and source scope
are settled; N4–N6 do not depend on the projected-gradient algorithm.

For each future packet, completion means matching the source assumptions and the
chosen setting, reusing the named public APIs, proving any listed bridge, compiling
when a build slot is authorized, checking the independent challenge, and obtaining
the required fidelity review. Those are separate milestones. A private helper, a
conditional algorithm theorem, or an upstream theorem on a different boundary model
does not alone discharge a packet. None of these execution steps was run in this
reading-only task.

