# AnalysisBase audit and refactoring priorities · refactor v4

**Date:** 10 December 2026  
**Source baseline:** [`7ee362da82437a82c8fc9ac106f601ed0580cfb1`](https://github.com/dlcvag/Lean4MFG/tree/7ee362da82437a82c8fc9ac106f601ed0580cfb1)  
**Status:** proposal based on a read-only source audit. No Lean compilation, challenge checking, kernel replay or performance measurement was run for this audit. The code sketches below have not been elaborated.  
**Scope:** AnalysisBase organization, proof reuse, theorem statements, downstream use, local tools and working methods. CI is deferred at the user's request.

This proposal follows [refactor_v1.md](refactor_v1.md), [refactor_v2.md](refactor_v2.md) and [refactor_v3.md](refactor_v3.md). It supersedes their AnalysisBase priorities where the work is now implemented or the current source supplies a better route. It does not authorize weakening challenge statements or changing the project's verification rules.

Unless otherwise specified, source paths are relative to `lean/AnalysisBase/`. Line numbers refer to the pinned baseline. New module names and new tooling commands are proposals, not claims that those modules or commands already exist.

## 1. Assessment and recommended order

The broad organization is sound. The four-library separation, independent paper packages, mathematical chapters and distinction between specifications, interfaces and implementations give the project a workable foundation. In the inspected AnalysisBase import graph, every direct import is rooted in AnalysisBase, Mathlib or TauCeti. There are no imports from PDEBase, MFG or paper packages. The four AnalysisBase modules importing TauCeti directly are interface modules.

The main maintenance problem is repeated mathematical infrastructure inside specialized files. Several long proofs reconstruct an abstraction or representation theorem that another module already exports. A second problem is that useful results sometimes live too high in the import graph, making reuse inconvenient and encouraging copies. A third is that some theorem hypotheses reflect the proof's original setting even after the proof has become more general.

The next pass should concentrate on the following targets.

| Priority | Target | Main benefit | Main qualification |
|---|---|---|---|
| 1 | Reuse the public isodiametric theorem in `Lp/HausdorffLebesgue` | Remove a large duplicated geometric argument from a measure comparison proof | Normalize the constants and preserve all edge cases |
| 1 | Reuse BV derivative representation in `BoundedVariation/WeakApproximation` | Replace a long private representation and uniqueness chain | Retain the cutoff and restriction facts used later |
| 1 | Reduce `Sobolev/CylinderLattice` to existing chain and negative-part rules | Consolidate several hundred lines of cylinder calculus | Preserve weak-derivative and trace hypotheses separately |
| 1 | Share interval mollification arguments | Eliminate copied approximation and convolution proofs | Keep finite-exponent convergence separate from endpoint bounds |
| 2 | Consolidate convex duality and remove unused assumptions | Improve the central duality API and eliminate repeated support arguments | Preserve old signatures as wrappers where contracted |
| 2 | Generalize weak limits and regularized variational inequalities | Reuse one limit argument across MFG and paper clients | Separate limit passage from existence of regularized solutions |
| 2 | Complete the temporal BV sectional reconstruction | Address a substantive missing challenge target using existing infrastructure | This is new proof work, with a coordinated import change |
| 3 | Split large files and improve declaration-level discovery | Reduce review and maintenance costs | Organize around mathematical interfaces, not arbitrary line counts |

The first four targets have unusually concrete reuse evidence. They should precede a broad folder reorganization. Removing repeated developments could save a few thousand lines across the first group, but this is an estimate, not a measured result. Savings depend on which independently useful lemmas are retained elsewhere.

## 2. Inventory and downstream importance

The inventory contains **609 modules under `lean/AnalysisBase/` and 209,030 lines**, excluding the root entry point `lean/AnalysisBase.lean`. The downstream scan covers 618 modules outside AnalysisBase: 202 in PDEBase, 44 in MFG, 15 in NumericsBase and 357 in paper packages.

In the table, an externally imported module is one reached from those downstream modules. These are module-import counts, not declaration-use counts.

| Chapter | Files | Lines | Imported directly from outside AnalysisBase | Reached transitively from outside AnalysisBase |
|---|---:|---:|---:|---:|
| Sobolev | 134 | 58,464 | 24 | 53 |
| BoundedVariation | 137 | 46,000 | 50 | 111 |
| Convex | 68 | 27,348 | 26 | 34 |
| Lp | 99 | 26,932 | 13 | 32 |
| FunctionalAnalysis | 61 | 21,015 | 5 | 11 |
| Domains | 40 | 11,905 | 15 | 21 |
| Monotone | 15 | 4,349 | 5 | 6 |
| TimeSpaces | 13 | 4,022 | 3 | 5 |
| GeometricMeasure | 5 | 2,649 | 0 | 0 |
| FixedPoints | 5 | 2,229 | 0 | 0 |
| Spec | 24 | 2,032 | 5 | 11 |
| Interface | 6 | 1,431 | 0 | 1 |
| Transport | 2 | 654 | 0 | 0 |
| **Total** | **609** | **209,030** | **146** | **285** |

Sobolev and BV together account for 271 files and 104,464 lines. This is where proof consolidation is likely to yield the largest immediate return.

The 324 modules not reached transitively from outside AnalysisBase are not automatically dead code. Some support other AnalysisBase results, and others are infrastructure for planned clients. Before extending one of these areas, identify a named downstream theorem that will use the addition.

The most widely reached foundational modules deserve particular care when changing imports.

| Module | Downstream modules reaching it |
|---|---:|
| `Spec.Domains.Torus` | 306 |
| `Lp.Reflexive` | 304 |
| `FunctionalAnalysis.Reflexive` | 304 |
| `Lp.Duality` | 304 |
| `Domains.TorusModel` | 291 |
| `Lp.MinkowskiIntegral` | 280 |
| `Domains.TorusWeakDerivative` | 280 |
| `Spec.Sobolev.Cylinder` | 245 |
| `Sobolev.Torus` | 243 |
| `Sobolev.Cylinder` | 242 |
| `BoundedVariation.SectionalBridge` | 200 |

The graph contains 917 direct imports between AnalysisBase modules. Of these, 213 are also reachable through another direct import in the same file, across 127 files. Treat this as a review list. A direct import can deliberately document the dependency of a proof; deleting it merely because a transitive path exists can make the file more fragile.

These figures are computed from the source tree and import declarations at the baseline. They measure structural exposure, not compilation time or mathematical importance.

## 3. Progress since the earlier proposals

Retire completed items from the active backlog. The following status concerns implementation visible in source, not checks rerun during this audit.

| Earlier target | Current evidence | Assessment |
|---|---|---|
| Interval primitives and absolutely continuous representatives | `Sobolev/IntervalWeakDerivative` exports `exists_test_primitive_Ioo` at line 103 and `exists_ac_rep_of_weakDeriv_Ioo` at line 353. IntervalCalculus, IntervalEmbedding and IntervalExtension use the shared module. | Implemented |
| Shared translation operator | `Lp/Translation:44` owns `shiftLp`. | Implemented |
| Haar mollification | `Lp/Mollification:198` supplies `mollifier_tendsto_lp_of_haar`; `Sobolev/BoxSobolevMollifier:42–60` forwards to it. | Implemented |
| Rectangle BV trace foundations | RectangleCutoff, RectangleCoordinates and RectangleTestDuality provide shared components. | Substantial progress; the long Green argument remains |
| Original convex conjugacy copies | The inspected consumers reuse the public conjugacy result. | Implemented |
| Test-field calculus | `BoundedVariation/TestFieldCalculus` owns the shared divergence facts. | Implemented |
| Classical box endpoints at infinity | Endpoint declarations are present in BoxTrace at lines 587 and 623, BoxPoincare at line 860 and BoxPoincareEndpoint at line 102. | Implemented |
| Diagonal weak subsequence extraction | `FunctionalAnalysis/ReflexiveGeneral` provides diagonal extraction at line 406 and extraction from uniform approximations at line 453. | Implemented |
| Bounded multiplier convergence | Torus clients share the result in `Sobolev/TorusLattice:40–108`. | Partly consolidated |
| BV representation reuse, Fenchel–Rockafellar consolidation, shared Rellich estimates | The duplication described below remains. | Open |

## 4. Immediate proof consolidation

### 4.1. Use the public isodiametric inequality

**Sources:** [Lp/HausdorffLebesgue.lean](../../lean/AnalysisBase/Lp/HausdorffLebesgue.lean), especially lines 38–1057, 1059, 1328 and 1369; [GeometricMeasure/Isodiametric.lean](../../lean/AnalysisBase/GeometricMeasure/Isodiametric.lean), line 185.

HausdorffLebesgue has about 1,400 lines. Its first large block develops Brunn–Minkowski machinery for unions of boxes and proves a private isodiametric estimate. The normalized estimate needed by the final measure comparison is already supplied by the public geometric theorem.

The private estimate uses the constant

\[
\frac{\operatorname{vol}(B(0,1))}{2^n}\,(\operatorname{ediam} A)^n.
\]

The public theorem uses the equivalent expression

\[
\frac{(\sqrt\pi)^n}{\Gamma(n/2+1)}
\left(\frac{\operatorname{ediam} A}{2}\right)^n.
\]

Add a short normalization lemma using the pinned Mathlib formula for the Euclidean unit ball. Then make the existing private statement a wrapper around the public result. The public theorem covers arbitrary sets and dimension zero; the private use has a positive-dimension assumption. Check the coercions and `ENNReal` arithmetic rather than importing stronger hypotheses from the old proof.

Once the wrapper elaborates, trace all uses of the old helper chain. Retain the Vitali argument beginning near line 1059 and the final normalized-measure result beginning near line 1328. The private isodiametric result is used in that final proof near line 1369.

If the private Brunn–Minkowski development has an identified independent client, move it into an appropriate geometric module with a clear public statement. Its possible independent value does not require retaining a second proof inside HausdorffLebesgue.

**Acceptance:** the final measure theorem has the same statement; dimension-zero, empty, unbounded and nonmeasurable cases remain covered wherever the public API covers them; the relevant client in `Domains/LipschitzArea` still builds. Reassess the line reduction after deciding whether to retain the Brunn–Minkowski result separately.

### 4.2. Reuse BV derivative representation and uniqueness

**Sources:** [BoundedVariation/WeakApproximation.lean](../../lean/AnalysisBase/BoundedVariation/WeakApproximation.lean), lines 30–662 and 920–929; [BoundedVariation/DerivativeInterface.lean](../../lean/AnalysisBase/BoundedVariation/DerivativeInterface.lean), lines 838–845.

WeakApproximation reconstructs a long private Riesz representation and uniqueness chain. Its local `gradient_mass_eq_variation` at lines 625–629 obtains an identity that is already the second component of `gradient_unique_mass`.

The proposed replacement proof is

```lean
-- In the current source namespace and context; not elaborated in this audit.
exact (gradient_unique_mass hΩ hD hD).2
```

Importing DerivativeInterface does not introduce an import cycle in the inspected graph. After that replacement, remove the newly unused chain, including the relevant local copies of `exists_bvFunctional`, `positive_lift`, `finite_positive_riesz`, `lifted_riesz`, `vector_riesz_representation`, `exists_sharp_gradient` and `gradient_unique_priv`.

Two parts need separate treatment. The `compact_cutoff` construction around line 103 is also used later near line 808, so retain it or move it to a suitable shared module. Preserve the restriction lemma at lines 631–657 and the open-set variation identity at lines 658–662; the latter is a plausible reusable public fact.

The final strict-convergence theorem tests the zero-extended derivative measures against ambient compactly supported continuous vector fields. Its variation convergence controls mass near the boundary. Preserve that statement and the boundary argument.

**Acceptance:** one representation theorem supplies the mass identity; later cutoff and restriction uses remain valid; the existing WeakApproximation challenge is unchanged. If DerivativeInterface itself changes, check its RectangleDerivative and CylinderL1Compactness clients as well.

### 4.3. Reduce CylinderLattice to existing calculus

**Sources:** [Sobolev/CylinderLattice.lean](../../lean/AnalysisBase/Sobolev/CylinderLattice.lean), lines 59–62, 455–541, 745–766 and 971–997; [Sobolev/CylinderDensity.lean](../../lean/AnalysisBase/Sobolev/CylinderDensity.lean), lines 945–993; [Sobolev/CylinderNegativePart.lean](../../lean/AnalysisBase/Sobolev/CylinderNegativePart.lean), lines 258–279 and 365–379; [the CylinderLattice challenge](../../Challenges/AnalysisBase/Sobolev/CylinderLattice.lean).

CylinderLattice is 999 lines and has no downstream production clients in the scanned baseline. Its local chain rules assume a smooth function vanishing at zero. CylinderDensity already exports `hasWeakTimeDeriv_comp_c1` and `hasWeakSpaceDeriv_comp_c1` under weaker differentiability assumptions and without that normalization.

Replace the smooth-zero chain rules with wrappers around those public results. Preserve the existing signatures where useful to clients or challenges. The import graph permits this reuse.

CylinderNegativePart already supplies time and space weak-derivative rules for the negative part. Obtain positive-part rules through

\[
f^+=(-f)^-,
\]

using the existing weak-negation lemmas around lines 745–748 and 763–766. Check that the resulting derivative convention is exactly the existing one: the multiplier is zero on the zero set. The graph-level `negative_part_sobolev` theorem at lines 365–375 also offers a route to the final split time/space result in CylinderLattice.

After those replacements, identify which limit and multiplier lemmas are still needed. A substantial portion of the first 744 lines may disappear, but retain independently useful facts that have real clients. Avoid optimizing a helper that the simpler proof eliminates altogether.

Weak-derivative statements are valid for arbitrary `T` in the current public results. Trace statements require their stated positivity assumptions. Preserve that distinction.

**Acceptance:** retain the four existing challenge targets for time positive parts, space positive parts, vanishing of the weak derivative on the zero set, and Sobolev maxima. Keep the terminal trace result and its hypotheses. The new proof should make the negative-part theorem the common source of the lattice operation.

### 4.4. Share interval mollification and weak convolution calculus

**Sources:** [Sobolev/IntervalCharacterizations.lean](../../lean/AnalysisBase/Sobolev/IntervalCharacterizations.lean), lines 500–752; [Sobolev/IntervalExtension.lean](../../lean/AnalysisBase/Sobolev/IntervalExtension.lean), lines 673–922; [Lp/Mollification.lean](../../lean/AnalysisBase/Lp/Mollification.lean), line 198; [Lp/BumpKernel.lean](../../lean/AnalysisBase/Lp/BumpKernel.lean).

The interval files contain closely matching approximation developments. The continuous-function approximation blocks at lines 569–657 and 740–828 have 89 corresponding lines. The weak-derivative convolution blocks at lines 713–752 and 883–922 have 40. The subtraction identity, support-thickening estimate and passage to a general `Lp` input are also repeated.

Use BumpKernel for normalization, positivity, smoothness and support control. Expose a standard shrinking-bump specialization of the Haar mollification theorem for the radius sequence `1 / (n + 1)`. Place the one-dimensional weak-derivative convolution identity in a low Sobolev module that both interval developments can import.

Keep the support bookkeeping explicit. A local interval theorem often needs a radius small enough to stay inside a chosen open set; a global approximation theorem does not supply that conclusion automatically.

**Acceptance:** one proof owns each convolution identity and each approximation step; existing interval results retain their support and exponent assumptions. Strong `Lp` convergence remains a finite-exponent result. Endpoint norm contraction is a separate statement.

## 5. Improve theorem statements and generality

### 5.1. Consolidate convex duality

**Sources:** [Convex/Calculus.lean](../../lean/AnalysisBase/Convex/Calculus.lean), lines 59–221, 320–424 and 496; [Convex/FenchelRockafellar.lean](../../lean/AnalysisBase/Convex/FenchelRockafellar.lean), lines 37–269, 414–524 and 649–733.

There are three substantial shared developments: 30 lines of extended-real algebra, a 131-line argument, and a supporting-subgradient proof with 105 corresponding lines after renaming the ambient space. Extract the reusable extended-real calculations and supporting-functional result into low modules. Reuse the existing public `perturbation_conjugate` and `perturbation_proper_convex_supported` results.

The lower-semicontinuity hypotheses `hfl` and `hgl` in `conjugate_sum_attained` at lines 691–703 and the subsequent Fenchel–Rockafellar result at lines 714–733 are not used mathematically by the inspected proofs; they occur only through discarded bindings. Introduce stronger underlying theorems without those arguments and derive the existing statements as compatibility wrappers.

Do not delete lower semicontinuity indiscriminately. The proof of `continuity_qualification_iff` near line 649 uses the corresponding hypothesis near line 667. Similarly, removing completeness is a separate candidate that needs a small elaborated prototype and a dependency check.

A useful consolidation is to derive the sum-conjugate theorem from the general duality theorem by taking `A = id` and replacing `f` with `f - p`. The mathematical identities are

\[
\inf_x\bigl(f(x)-\langle p,x\rangle+g(x)\bigr)
=-(f+g)^*(p),
\]

and

\[
(f-\langle p,\cdot\rangle)^*(-q)=f^*(p-q).
\]

The existing `conjugate_translate_add_linear` result provides the translation identity. Prove the required properness, qualification and finiteness before rewriting extended-real subtraction. Obtain the attained decomposition first, then combine it with the weak inequality for arbitrary decompositions.

**Acceptance:** a shared support argument underlies both clients; the stronger theorem has explicit minimal assumptions; existing challenge-facing statements follow from it; extended-real exceptional cases remain justified.

### 5.2. Share weak lower semicontinuity and weak limits

**Sources:** [FunctionalAnalysis/WeakTopologyBasics.lean](../../lean/AnalysisBase/FunctionalAnalysis/WeakTopologyBasics.lean), lines 142–220; [FunctionalAnalysis/WeakConvergence.lean](../../lean/AnalysisBase/FunctionalAnalysis/WeakConvergence.lean), lines 36–103; [FunctionalAnalysis/WeakClosure.lean](../../lean/AnalysisBase/FunctionalAnalysis/WeakClosure.lean), lines 83–119; [Monotone/MixedVariationalInequality.lean](../../lean/AnalysisBase/Monotone/MixedVariationalInequality.lean), lines 36–85 and 143–254.

The three `_aux` proofs in WeakTopologyBasics repeat the corresponding WeakConvergence arguments. Import the shared facts and retain the bundled `weakStar_convergence_properties` API.

WeakClosure has a sequential weak lower-semicontinuity proof, while MixedVariationalInequality contains a filter formulation of the same general mechanism. Establish one public theorem for an extended-real convex lower-semicontinuous function with the required exclusion of `⊥`, over a nontrivial filter. Derive sequence versions from it. Review related proofs in `Convex/WeakLowerSemicontinuity` against the same sublevel-set separation argument.

Keep the hypotheses that make the filter statement meaningful. In particular, retain `[l.NeBot]`; do not infer boundedness of the entire range of an arbitrary convergent net from convergence.

In the Minty step of MixedVariationalInequality, continuity is used along the segment approaching the test point, at lines 232–250. The existing hemicontinuity notion in `Spec/Monotone/Basic:45` is a candidate for the actual hypothesis. Generalize that implication separately. The finite-dimensional existence argument can still require its stronger continuity assumptions.

### 5.3. Separate regularization existence from passage to the limit

**Sources:** [Monotone/VanishingRegularization.lean](../../lean/AnalysisBase/Monotone/VanishingRegularization.lean), lines 62–96 and 144–189; [Monotone/AffineVariationalInequality.lean](../../lean/AnalysisBase/Monotone/AffineVariationalInequality.lean), lines 27–41; [Monotone/OperatorCalculus.lean](../../lean/AnalysisBase/Monotone/OperatorCalculus.lean), lines 31–46; [MFG/Weak/PowerGrowthExistence.lean](../../lean/MFG/Weak/PowerGrowthExistence.lean), lines 31–42; [the congestion limit proof](../../examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Congestion/Limit.lean), lines 28–50.

The strong regularized-solution extraction theorem reconstructs a norm bound at lines 155–159 and uses strict positivity only through nonnegativity at line 165. Its core limit result should accept a bounded-range hypothesis and nonnegative regularization parameters directly. Preserve a wrapper for the existing statement.

The MFG power-growth client already starts with a bounded-range hypothesis, converts it to a numerical bound, and then feeds that bound to a theorem that reconstructs boundedness. Remove this round trip. The congestion paper also has a manual bounded weak-subsequence extraction with separate solution and test sets; a shared theorem should allow that distinction.

Keep three levels separate: extraction of a weakly convergent subsequence from boundedness, passage to a weak variational inequality, and the stronger conclusion supplied by monotonicity or hemicontinuity. The extraction itself does not need operator monotonicity.

Strict positivity may still be needed to construct regularized solutions or establish their coercivity. Conversely, `weak_vi_of_regularized_weak_vi` at lines 76–96 permits arbitrary parameter signs under its existing assumptions. Do not strengthen that theorem merely to match the extraction theorem.

The monotonicity of `A + c • B` already follows from OperatorCalculus. A proposed replacement is

```lean
-- In the existing context; inspected but not elaborated in this audit.
exact IsMonotoneOperator.add hA (IsMonotoneOperator.smul hc hB)
```

The injectivity argument in `AffineVariationalInequality:27–41` is unused by the inspected proof. Remove it from a stronger core statement after elaboration and retain the old theorem as a wrapper if its signature is contracted.

### 5.4. Separate monotone solvability from contraction algorithms

**Sources:** [Monotone/BrowderMinty.lean](../../lean/AnalysisBase/Monotone/BrowderMinty.lean), line 33 and lines 116–193; [Monotone/Stampacchia.lean](../../lean/AnalysisBase/Monotone/Stampacchia.lean), lines 44–161; [FunctionalAnalysis/HilbertProjection.lean](../../lean/AnalysisBase/FunctionalAnalysis/HilbertProjection.lean), lines 44–69; [Convex/Uzawa.lean](../../lean/AnalysisBase/Convex/Uzawa.lean), lines 92–116; [Monotone/MixedVIFiniteDimension.lean](../../lean/AnalysisBase/Monotone/MixedVIFiniteDimension.lean), lines 230–254.

The existing Browder–Minty theorem can support a reusable result for a hemicontinuous strongly monotone operator on a reflexive Banach space. For strong monotonicity constant `c > 0`, derive coercivity from the estimate based at zero, obtain surjectivity, prove injectivity and obtain the inverse bound

\[
\|A^{-1}(f)-A^{-1}(g)\|\le c^{-1}\|f-g\|.
\]

This conclusion does not require a Lipschitz assumption on `A`. State it with the precise reflexivity and domain hypotheses of the existing theorem, and check a small prototype before migrating clients.

Retain the Lipschitz assumption in the constructive contraction argument. BrowderMinty and Stampacchia repeat the same Hilbert-space forward-step estimate, with

\[
\rho=\frac{c}{L^2+c^2},\qquad
k=\sqrt{\frac{L^2}{L^2+c^2}}.
\]

Extract that estimate as a shared lemma. Derive the projected iteration using nonexpansiveness of projection.

The projection modules also repeat the algebra that combines two projection inequalities into firm nonexpansiveness, followed by ordinary nonexpansiveness. Share the inner-product calculation while keeping the hypotheses used to construct the projection in the appropriate existence theorem.

### 5.5. Extract the signed Sobolev inequality from CapacitySpace

**Source:** [Sobolev/CapacitySpace.lean](../../lean/AnalysisBase/Sobolev/CapacitySpace.lean), particularly lines 50–55, 428–443, 821, 1314 and 1628.

CapacitySpace has 2,047 lines. The Gagliardo–Nirenberg argument is useful beyond its capacity-specific packaging. Its wrapper destructures the nonnegativity condition without using it in the inequality proof.

Expose the inequality for signed functions under its actual hypotheses: `MemLp f p*`, `MemLp g p`, the relevant weak-gradient relation and `1 ≤ p < n`. Then derive the capacity-space result from that theorem.

Preserve integrability explicitly. The local `HasWeakGradient` definition at lines 50–55 expresses an integral identity; it does not itself provide all the integrability required by a more general Sobolev statement. Avoid relying on totalized integrals or silently treating mixed exponents as membership in one `W¹,p` space.

Split the file around the inequality, lattice operations, weighted constructions and supremum construction when these interfaces are extracted. A bridge to an open-set weak-gradient API is a separate task, with local integrability included in its statement.

## 6. Temporal BV reconstruction and its dependency structure

**Sources:** [the SectionalBridge challenge](../../Challenges/AnalysisBase/BoundedVariation/SectionalBridge.lean), lines 52–85; [BoundedVariation/SectionalBridge.lean](../../lean/AnalysisBase/BoundedVariation/SectionalBridge.lean), lines 56–145, 365, 416 and 452; [BoundedVariation/SignedDisintegration.lean](../../lean/AnalysisBase/BoundedVariation/SignedDisintegration.lean), line 118; [BoundedVariation/IntervalRepresentative.lean](../../lean/AnalysisBase/BoundedVariation/IntervalRepresentative.lean), lines 170 and 293; [BoundedVariation/CylinderTimeSections.lean](../../lean/AnalysisBase/BoundedVariation/CylinderTimeSections.lean), line 115; [BoundedVariation/CylinderTimeMarginal.lean](../../lean/AnalysisBase/BoundedVariation/CylinderTimeMarginal.lean).

This is the highest-value substantial new proof identified in the audit. The outstanding challenge asks for a jointly measurable representative, almost-everywhere normalized BV time sections, sectional signed derivative measures, measurable and integrable evaluations, finite integrated variation, integration by parts and rectangle reconstruction.

Much of the necessary infrastructure exists. SectionalBridge already proves absolute continuity of the spatial marginal of the temporal derivative's variation, namely `(Prod.snd)_* |μ| ≪ torusMeasure d`, together with measurability of sectional cumulative functions and a variation identity. SignedDisintegration supplies signed measure disintegration. IntervalRepresentative supplies normalized cumulative representatives and their variation and integration-by-parts properties. CylinderTimeSections identifies section differences with the time derivative measure on `(s,t]`.

### 6.1. Correct the import direction first

Currently CylinderTimeMarginal imports SectionalBridge, and CylinderTimeSections imports CylinderTimeMarginal. Consequently SectionalBridge cannot simply import CylinderTimeSections for reconstruction.

Make these coordinated changes.

1. Move smooth periodic separation and **both** positive-measure and signed-measure determination from SectionalBridge into a lower torus module, provisionally `Domains/TorusMeasureDetermination`.
2. Remove the SectionalBridge import from CylinderTimeMarginal. Import IntervalRepresentative directly for `interval_derivative_iff_normalized`.
3. Have CylinderTimeSections use CylinderTimeMarginal and the new measure-determination module. Update CylinderPositivity to use the latter as appropriate.
4. Let SectionalBridge import CylinderTimeSections and SignedDisintegration for the reconstruction theorem.

The new measure-determination module must not depend on CylinderPositivity, CylinderTimeSections or SectionalBridge. Check the import graph after the extraction. Moving only the signed-measure theorem does not complete this change.

The 200 downstream modules currently reaching SectionalBridge partly reflect these lower facts being located there. Measure the dependency reduction after moving them; do not assume all those clients need the reconstruction theorem.

### 6.2. Proposed proof route

This is a route to prototype, not an already verified proof.

1. Use absolute continuity of the spatial marginal of the temporal derivative's variation to obtain signed disintegrated measures `ν x` over the spatial variable.
2. Define the sectional cumulative function `F(t,x) = ν x (Iic t)` and use the existing measurability result.
3. Combine section-measure equality with disintegration to obtain equality of the corresponding densities. For suitable times `s ≤ t`, this gives `u(t,x) - u(s,x) = F(t,x) - F(s,x)` almost everywhere in `x`.
4. Choose one good reference time `s₀`. Choose a measurable representative of the integrable slice `u(s₀, ·)` and define `c(x)` from that representative minus `F(s₀,x)`.
5. Set `v(t,x) = F(t,x) + c(x)`. Treat `t ≥ s₀` and `t < s₀` explicitly, then use Fubini to prove equality to `u` almost everywhere on the cylinder.
6. Establish the almost-everywhere support of `ν x` in the prescribed interval and the finite `ENNReal` integral of sectional variation. Use the existing variation identity with the complement of the interval for the support step.
7. Apply the interval cumulative-representative theorem to obtain the required normalization, BV sections, derivative measure and variation. Expose or relocate the currently private `cumulative_add_const_interval_ibp` if needed.
8. Prove the remaining measurable evaluation, integrability and rectangle identities with the quantifiers and endpoint conventions in the challenge.

The subtle points are the common exceptional sets, the measurable reference slice, equality of densities before pointwise claims, endpoint atoms and the conversion from sectional statements to cylinder-almost-everywhere equality.

**Acceptance:** all components of the existing challenge target are proved with its current hypotheses. The new import graph is acyclic, the foundational measure-determination facts have independent clients, and the note no longer describes an absent solution module when a partial solution module exists.

## 7. Further consolidation targets

The following are worthwhile smaller packets after the first group. Each needs a reference search before deleting the old helper.

| Sources | Proposed change | Qualification |
|---|---|---|
| `BoundedVariation/Coarea:1296–1424` and `SmoothVariationLemmas:221–349` | Share the public small-error mollification argument | The inspected proof blocks contain 128 corresponding lines |
| `BoundedVariation/BoxCompactness:51–100`, `BoundedVariation/Coarea:59–108`, `VariationDensity:37–86` | Share the dual-pairing and lower-semicontinuity argument | State the measure and integrability assumptions once |
| `Sobolev/CylinderPoincare:45,123` and `CylinderSmoothing:32,83` | Share almost-everywhere spatial slicing | Preserve the common-null-set requirements |
| `Sobolev/TorusRellich:151` and `CylinderRellich:128` | Share the smooth translation estimate | Normalize multiplication order before comparing proofs |
| `Sobolev/TorusRellich:451` and `CylinderSmoothing:292` | Reuse the periodic smoothing kernel construction | A low `Domains/TorusSmoothing` module is a possible home |
| `Sobolev/Torus:245`, `Cylinder:343`, `BoxSobolev:291` | Share `separable_dual_pi` in FunctionalAnalysis | Avoid pulling Sobolev geometry into the generic fact |
| `Sobolev/TorusLattice:110`, `TorusProducts:345`, `TorusChainRule:38`, `TorusLipschitz:30` and `TorusSobolevEmbedding:92–127` | Derive the repeated `toW11` operations from exponent monotonicity | Extract a low-dependency result without Morrey or Poincare imports |
| `FunctionalAnalysis/EberleinSmulian:123–140` and `ReflexiveGeneral:156–173` | Share `tendsto_of_eventually_abs_sub_lt_one_div` | Keep it near the sequence convergence API |
| `BoundedVariation/BoxBVTimeMarginal:372,437` and `DomBVTimeMarginal:221,287` | Share the scalar initial and terminal moment arguments | Preserve `Iic`/`Ici` orientation and trace atoms |
| `MFG/Weak/PowerGrowthRegularized:324–355,359–393` | Derive the specialized lower bound from the later general one | Keep application-specific constants readable |

Bounded multiplier convergence is another candidate for a genuinely general result. `Sobolev/TorusLattice:52` describes `Lp` convergence in its documentation, while the assumption is almost-everywhere convergence. Correct the documentation. A shared theorem over a general measure for `1 ≤ p < ∞` should follow from the existing Nemytskii convergence machinery and the domination `2 |C| |g|`. Preserve endpoint distinctions and check whether the cylinder cleanup removes its local client first.

## 8. Organization and large-file management

### 8.1. Preserve the main architecture

Keep the library boundaries, paper packages and separation of statements from solutions. The root AnalysisBase entry point is small, but the Lake configuration uses globs to include the library modules. Its small size is not evidence that most files are excluded from the build.

Introduce subfolders gradually when extracting a mathematical interface. Natural groups include interval, open-set, box, torus, cylinder, boundary and capacity results within Sobolev; derivative measures, approximation, sectional results, domains and traces within BV; and convergence, duality, inequalities, convolution and compactness within Lp.

Keep compatibility import paths while clients migrate. A mass renaming before proof consolidation would impose review and fingerprint costs without resolving the repeated mathematics.

### 8.2. Move facts to the lowest useful mathematical layer

Several geometric-measure results currently live in Lp, including HausdorffLebesgue, LinearCoarea, LinearJacobian, LipschitzLevelSets and ApproximateDifferentiability. Move them toward GeometricMeasure as they are refactored, retaining import facades where useful.

`Lp/TestPositivity` imports cylinder positivity, a cylinder Sobolev bridge, weighted-integral material and temporal BV marginal results. It has 37 transitive prerequisites and is reached by 117 downstream modules. Separate the general measure-density positivity argument, periodic test approximation and cylinder consequence. This is a concrete instance where a low-level-looking import hides a large dependency chain.

`Sobolev/Cylinder` imports reflexivity machinery for results around lines 163 and 262. Consider moving graph reflexivity and duality into an optional companion module so basic calculus clients can avoid those dependencies. Measure the effect on actual client imports before making it a priority.

### 8.3. Split long proofs at mathematical boundaries

There are 17 AnalysisBase files over 1,000 lines, including five over 1,500. CapacitySpace and LegendreCharacterizationLemmas are immediate candidates. Other large modules include SpectralIntegral, HausdorffLebesgue, Hypoelliptic, RectangleZeroSlices, PerturbationLagrangian, RectangleDerivative, RieszThorin, SpectralFamily, SobolevLines, DualOfContinuous and IntervalCharacterizations.

The problem is often a long theorem body as much as a long file. Examples include the roughly 499-line directional trace/Green proof in RectangleTrace, and long constructions for Whitney extension, the Hille–Yosida squared domain, deformation, capacity suprema, spectral families and the endpoint Marcinkiewicz argument.

Extract intermediate results that have a mathematical statement: an algebraic identity, an estimate, a convergence lemma or a construction with an invariant. Avoid helpers that merely package the next few tactic lines and expose no reusable fact.

For [Convex/LegendreCharacterizationLemmas.lean](../../lean/AnalysisBase/Convex/LegendreCharacterizationLemmas.lean), the existing material suggests three units: base calculus around lines 58–666, geometry around lines 667–1560 and recovery around lines 1561–1965. Preserve the corrected hypotheses and counterexamples documented near lines 37–47. Place shared matrix facts low enough for recovery without making implementation details into an unnecessary public API.

As a review heuristic, inspect theorem bodies exceeding about 150 lines and justify those exceeding about 300. This is an advisory practice, not a proposed new mandatory gate. The existing repository file-length policy continues to apply to implementation work.

## 9. Tools and working methods

### 9.1. Preserve the existing correctness infrastructure

The baseline contains 209 AnalysisBase challenge files with 702 target declarations. Challenges directly import specifications, interfaces or Mathlib. Twenty-one reach torus implementation prerequisites through the domain interface. That is a dependency to understand and document; it does not by itself establish that a challenge imports the solution of its own target.

Keep exact statement comparison, dependency-meaning checks, axiom checks and kernel replay. Keep the distinction between source implementation, challenge checking and independent review. The build path in `tools/mfg.py:1105–1120` covers the root libraries and challenges before paper packages; the small root file alone does not describe that coverage.

The recorded replay-receipt mechanism also has a full-replay backstop. Its presence in the tools is a source-level finding, not evidence that a fresh replay passed during this audit. This proposal does not call for relaxing it.

### 9.2. Build a declaration-level discovery index

**Source:** [tools/lean/Export.lean](../../tools/lean/Export.lean), lines 317–360 and 405–410.

The exporter already collects statement dependencies, proof uses and ranges for declarations requested by notes or challenges. For other public declarations it provides much less detail. Extend it with an optional analysis mode covering all project declarations, including private helpers, while marking generated declarations explicitly.

Keep this analysis output separate from correctness fingerprints. A search index can be regenerated and enriched without changing the meaning of an audit record.

The following command names are proposals only.

| Proposed command or capability | Useful output |
|---|---|
| `deps` | Statement dependencies and proof dependencies, reported separately |
| `users` | Declaration callers, including private helpers and downstream paper clients |
| `duplicates` | Exact proof copies, matching elaborated types and candidates for common generalization |
| `unused` | Helpers with no callers, with public API and generated-declaration qualifications |
| `imports --redundant` | Alternate import paths and the declarations actually used from each import |
| `impact` | Reverse dependency closure and candidate downstream modules to rebuild |
| `generalize` | Syntactically unused assumptions and stronger-setting candidates for manual review |
| `profile` | Declaration elaboration costs and reproducible module rebuild timings |
| `refactor-report` | Before/after counts, migrated clients, preserved contracts and measured costs |

Duplicate detection should distinguish exact source copies, equal elaborated statements, specialization of a stronger theorem and equivalence after normalization. The last two require mathematical review. Similar names or tactic text alone are insufficient.

### 9.3. Require a short reuse investigation before a long proof

For a substantial new infrastructure theorem, record the closest results in the pinned Mathlib, TauCeti interface and project library. State why direct reuse fails, identify the smallest useful generalization and name the intended client.

This should be brief and concrete. A useful record is a theorem name, the mismatch in hypotheses or conclusion, and the proposed adapter. It is not a literature review or an additional approval process.

Develop proofs in layers: algebra, analytic estimate, convergence, existence and application. For example, a contraction estimate should be reusable without carrying the complete variational-inequality existence proof, and weak subsequence extraction should be available without an operator's monotonicity hypotheses.

Evaluate refactors through eliminated proof copies, fewer unnecessary assumptions, named clients reusing the result, elaboration cost and downstream rebuild cost. Line count is a supporting measure, not the objective.

### 9.4. Make the ledger distinguish missing mathematics from missing contracts

**Sources:** [docs/ledger.csv](../ledger.csv); `tools/coherence.py:288–331`; `tools/mfg.py:4853–4875`; the AnalysisBase notes and challenges at the pinned baseline.

The baseline has 706 AnalysisBase notes: 653 theorem notes and 53 definition notes. It records 637 checked theorem notes, comprising 621 approved and 16 pending review; two theorem notes with statements but without checked proofs; and 14 theorem notes without formal statements. Across all notes, 680 are approved and 26 pending.

Thus approximately 97.5% of the recorded theorem notes are marked checked. This is not a percentage of all AnalysisBase declarations, all required mathematics or all results needed by future MFG papers.

The two theorem notes without checked proofs correspond to four outstanding targets. The full Marcinkiewicz note has three targets without its production module; the SectionalBridge note has one outstanding target in a module that already proves other targets.

The 14 notes without formal statements concern 11 CubeTorus transfer results and three maximal-monotone results whose Lean implementations already exist. These are contract-coverage gaps, not 14 absent proofs. Four of these notes are already approved, illustrating why review and statement coverage need separate reporting. The current CubeTorus contract covers only four smooth-periodic targets, not the 11 transfer results.

Improve the status model to distinguish proposed, formally stated, implemented with missing contract, partially checked, challenge checked, review approved and release eligible. These can be separate fields or derived labels; avoid forcing independent facts into one misleading progress number.

The `awaiting_contract` logic should check each declaration. An intersection between a packet's modules and noted solution modules does not establish that all of its intended declarations have challenge statements.

Update generated records through their owning tools. Do not repair the generated ledger by editing CSV rows manually.

### 9.5. Improve the specificity of review-change reporting

**Sources:** `tools/mfg.py:3107–3170` and `4976–4988`; `tools/project.py:358–388`; [docs/SPEC_CHANGES.md](../SPEC_CHANGES.md).

The trusted-layer check currently establishes that SPEC_CHANGES was touched when relevant files changed. Strengthen the report so each changed specification, interface or challenge declaration is associated with a reason and a classification: equivalent reformulation, stronger conclusion, weaker assumptions or a deliberately changed contract. A log-file change alone does not explain each mathematical change.

Align the early `audits-at-risk` warning with the inputs used by the actual fingerprint. A production-module-only warning can miss challenge changes, note text, dependency pins or paper metadata. The final fingerprint validation still protects the recorded audit; this recommendation concerns an earlier and more accurate warning so review work is not wasted.

Keep independent review focused on statement fidelity, assumptions, meaning of dependencies and the mathematical argument. Passing the compiler does not answer those questions on its own.

### 9.6. Refactor the orchestration script incrementally

`tools/mfg.py` is about 6,600 lines at the baseline. It combines build orchestration, export, verification, landing, audit records, delegation and analysis. Extract cohesive components behind the existing command-line interface as those areas are changed.

The existing separate modules for build locks, coherence, project data, replay caching, the work queue and Lean style are useful precedents. Preserve their ownership boundaries and transaction behavior. Splitting the script is a maintenance project, not a reason to change the verification contract or add new dependencies.

## 10. Implementation packets and validation

The proposal can be implemented in small packets with independent mathematical review. Do not combine a theorem generalization, a large file move and tooling changes in one packet.

### Packet A — direct reuse with stable statements

Start with BV derivative representation, weak-topology helper reuse, monotone operator algebra and interval mollification. Then tackle the isodiametric wrapper and CylinderLattice reduction. Each packet should first establish the replacement, migrate clients and only then remove unused helpers.

**Done when:** existing public statements and challenges are preserved; the duplicate proof is removed or has an explicit remaining client; affected modules and relevant downstream clients build under the repository's local workflow.

### Packet B — stronger reusable theorem statements

Introduce the convex duality cores with fewer assumptions, the shared filter-based weak lower-semicontinuity result, bounded-range regularization limits, the signed Sobolev inequality and the strong-monotonicity solvability theorem. Preserve compatibility wrappers where contracted.

**Done when:** each generalization has an elaborated prototype, its assumptions are independently reviewed, and at least one named client becomes simpler. Existing challenge statements remain derivable.

### Packet C — temporal BV reconstruction

Perform the coordinated measure-determination extraction and import changes, then prove the reconstruction theorem in stages. Review the measurable representative, exceptional sets and endpoint conventions explicitly.

**Done when:** the entire existing challenge target is proved, its downstream import structure is cleaner, and the note accurately describes the implemented and checked components.

### Packet D — organization and discovery

Build the declaration index, repair contract-status distinctions, improve change-impact reporting, and split large files as their interfaces become clear. Keep the command-line interface and compatibility imports stable during migration.

**Done when:** future duplicate searches and caller searches are reproducible; reports distinguish proof status from contract status; the reorganized modules have clear mathematical ownership and demonstrated clients.

### Local implementation workflow

Follow the existing AGENTS.md and plan.md rules. Use a focused branch or delegated work area, run `preflight`, build the changed modules through `with-slot`, and check the identified downstream consumers. Use the existing challenge, review and landing mechanisms for the work they govern. Do not run a redundant full `mfg.py check` before every landing; the repository already specifies when the full check is appropriate.

A refactor report should state the source baseline, declarations changed, hypotheses changed, wrappers retained, clients migrated, checks actually run and any remaining limitation. Record measured timings only when measured under comparable conditions. An uncompiled sketch remains a proposal until elaborated.

For the next development cycle, allocate a regular share of effort to consolidation alongside new theorem work. An initial allocation around a quarter is reasonable to try, then revise it using the actual reduction in repeated proofs and the needs of the next MFG clients. This is a planning suggestion, not a mandatory quota.

## 11. Completion criteria for this proposal

- The repeated representation, mollification, isodiametric and cylinder-lattice proofs have a single reusable source where the mathematical statements permit it.
- Stronger cores use the assumptions their proofs need, with existing contracted statements preserved as consequences.
- Temporal BV reconstruction is either completed against the current challenge or accompanied by a precise remaining mathematical obstacle.
- Large-file splits expose mathematical interfaces and avoid unnecessary downstream imports.
- Discovery tools distinguish module reachability from actual declaration use.
- Progress reports distinguish existing implementations, missing contracts, checked proofs and independent reviews.
- Every implementation packet records its actual validation and leaves the current trust and review requirements intact.

The most valuable immediate change is to make existing infrastructure easier to find and reuse. The code already contains many of the abstractions needed for the next pass; the first priority is to connect their clients and remove the parallel proofs.
