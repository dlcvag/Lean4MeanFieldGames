# Fidelity comparison: Wasserstein-Marginal-Maps

## Premises recorded before opening Lean or challenges

All seven assigned notes have `sources: []` and explicitly identify the material as project definitions or lemmas. There is therefore no printed source theorem whose premises can honestly be reconstructed. Under plan.md section 7 (project lemmas), the following is an independent mathematical specification recorded before reading the statement or implementation, not a quotation attributed to an unavailable source.

For every pair of complete separable real normed spaces E,F and every μ in P₂(E×F) equipped with the Euclidean product norm, coordinate pushforwards are well-defined elements of P₂(E),P₂(F). Each coordinate projection has Lipschitz constant 1. No independence or product-law assumption is part of the definition.

Citation check: the shared `literature/` collection contains neither the Villani book nor the Carmona–Delarue books informally mentioned in this group of notes. `bibliography/mfgv10_nn.bib` contains `Villani2008`, `Villanithebook`, and `carmona2018probabilistic`; bibliography entries do not verify passages. No source-specific standing assumptions are inferred from those informal references.

## Verdict and correspondence

Verdict: PASS

Both marginal definitions are exactly pushforwards by the coordinate maps. The two assigned coordinate-Lipschitz lemmas have the advertised constant 1. The note is a project definition, with no claimed printed-source transcription and no challenge. The assigned declarations occur in `lean/AnalysisBase/Spec/Transport/Law.lean:111`, `:118`, `:123`, and `:129`.

## Binder inventory

The normed-group rows occur in all four declarations. The measurable/Borel/countability/completeness rows occur in the marginal definitions; the two coordinate lemmas explicitly omit all of those instances. The latter therefore hold on arbitrary normed additive groups, a justified strengthening. μ is an actual function input even though the definitions use arrow notation.

| Binder or hypothesis | Classification | Scope and mathematical meaning |
|---|---|---|
| `E : Type*` | typing | Universally quantified target carrier. |
| `NormedAddCommGroup E` | ruled (plan.md section 14, measure theory and target spaces) | Normed additive group; scalar multiplication is unnecessary. See the independent proof below. |
| `MeasurableSpace E` | typing | Measurable structure on the target. |
| `BorelSpace E` | ruled (plan.md section 7, project lemmas) | That measurable structure equals the Borel sigma algebra. |
| `SecondCountableTopology E` | ruled (plan.md section 7, project lemmas) | Separable metric target; used for the Polish/Borel Wasserstein setting. |
| `CompleteSpace E` | ruled (plan.md section 7, project lemmas) | Complete target; together with separability, Polish. |
| `F : Type*` | typing | Universally quantified target carrier. |
| `NormedAddCommGroup F` | ruled (plan.md section 14, measure theory and target spaces) | Normed additive group; scalar multiplication is unnecessary. See the independent proof below. |
| `MeasurableSpace F` | typing | Measurable structure on the target. |
| `BorelSpace F` | ruled (plan.md section 7, project lemmas) | That measurable structure equals the Borel sigma algebra. |
| `SecondCountableTopology F` | ruled (plan.md section 7, project lemmas) | Separable metric target; used for the Polish/Borel Wasserstein setting. |
| `CompleteSpace F` | ruled (plan.md section 7, project lemmas) | Complete target; together with separability, Polish. |
| `μ : WassersteinSpace 2 (WithLp 2 (E × F))` | ruled (plan.md section 7, project lemmas) | Argument of each marginal map, implicit in the arrow notation. |
| `z : WithLp 2 (E × F)` | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Bound argument of each coordinate map. |
| `w : WithLp 2 (E × F)` | ruled (plan.md section 7, project lemmas) | Second point universally quantified when LipschitzWith is expanded. |
| `WithLp 2 (E × F)`: first coordinate in E | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | First actual product component. |
| `WithLp 2 (E × F)`: second coordinate in F | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Second actual product component. |
| `fact_one_le_two.out : 1 ≤ (2 : ℝ≥0∞)` | typing | Proved arithmetic instance; no user hypothesis. |
| `WassersteinSpace 2 T`: underlying `ProbabilityMeasure T` | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | For every target T used here; the measure and mass-one proof are bundled. |
| `ProbabilityMeasure T`: mass-one proof | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Its underlying measure has total mass one; this is the only probability subtype property. |
| `WassersteinSpace 2 T`: `HasFiniteMoment 2` proof | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Exactly finite second moment; no extra regularity, support, or attainment assumption. |
| `HasFiniteMoment`: basepoint `x : T` | ruled (plan.md section 14, measure theory and target spaces) | Existential, not a prescribed center. Equivalent to using zero in a normed group under a finite measure. |
| `HasFiniteMoment`: `MemLp (edist x ·) 2 μ` | ruled (plan.md section 7, project lemmas) | Finite square-distance moment, including measurability; all distances are finite here. |

## Separate definition verdicts

| Definition | Body | Carrier/type | Representatives | Characterization | Arbitrary choice |
|---|---|---|---|---|---|
| marginalFst | PASS: WassersteinSpace.map by z ↦ (WithLp.ofLp z).1 | PASS: P₂(E×₂F) → P₂(E) | PASS: laws are actual measures; proof fields do not affect output | PASS: underlying measure is exactly the first pushforward | PASS: no choice of a coupling, disintegration or conditional law |
| marginalSnd | PASS: same construction with coordinate .2 | PASS: P₂(E×₂F) → P₂(F) | PASS: independent of subtype proof fields | PASS: exactly the second pushforward | PASS: same canonical construction |

## Independent proof and theorem checks

For z=(x,y) and w=(x′,y′), the Euclidean product norm gives
‖x−x′‖² ≤ ‖x−x′‖²+‖y−y′‖² = ‖z−w‖²,
and similarly for y. Nonnegativity permits square roots, so both coordinate maps are 1-Lipschitz. This proof works in normed additive groups, requires no scalar multiplication, and makes the section 14 generalization explicit. The two projection theorems state this exact bound; they do not merely prove continuity.

Coordinate projections are continuous and Borel measurable. Pushing forward a probability measure preserves mass one. The pointwise bound ‖x‖² ≤ ‖(x,y)‖² gives finite second moment for the first marginal, and similarly for the second. Hence the definitions are well typed as finite-moment laws. TauCeti's map body at `.lake/packages/TauCeti/TauCeti/MeasureTheory/OptimalTransport/Wasserstein/Pushforward.lean:266` constructs precisely the probability pushforward and proves its moment property. Its coe_map equality at line 276 identifies the measure; there is no different map selected merely because it satisfies a bound.

The parameters supplied to that map (measurability of distance, measurability of projection and the Lipschitz proof) are proved from the displayed instances; they are not extra assumptions on μ. They do not conceal an optimizer or a chosen marginal. The completeness/separability conditions are explicitly in the note and give the common Polish Wasserstein setting. The coordinate lemmas do not need them, as the independent proof shows. The value 1 depends on neither dimension nor law. There are no existential witnesses or adjustable constants.

## Nonvacuity, readability and traps

For E=F=ℝ, the joint Dirac law δ_(a,b) maps to δ_a and δ_b. A joint law on {(0,0),(1,1)} retains its corresponding marginals; the definitions do not turn it into the independent product. Empty targets cannot occur because normed additive groups have zero. The carrier is `WithLp 2 (E × F)`, which enforces the Euclidean product norm described in the note.

There is no arbitrary zero branch. No integral is used in the definition without a moment proof; norm-squared integrability follows from the actual finite-moment predicate. No zero derivative, division, scalar-duality assertion, compact-support condition or L¹ compactness argument is present. The fixed exponent 2 serves the joint L² law application. All hypotheses translate directly into standard probability and metric language, and the definitions are the full marginal operations, not merely maps consistent with some special example.

## Mechanical checks and limits

`mfg.py coherence` was run without `--write`. No note-specific mechanical warning was emitted. It emitted no argument-free Prop/disguised-theorem warning for any of the audited declarations. The global failure was only `docs/ledger.csv is out of date`; the informational count was 401 upstream declarations lacking notes. These record issues are not mathematical hypotheses and were not repaired. This audit inspected statements, definitions, proofs and the pinned dependency sources; it did not run a fresh build, kernel replay, or challenge checker. No other comparison or seeded-test expectation was read.

Form validation: the required `mfg.py audit-form` invocation accepted all seven comparisons, including this one. No audit record was created.
