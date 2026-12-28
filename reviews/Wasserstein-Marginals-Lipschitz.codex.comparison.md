# Fidelity comparison: Wasserstein-Marginals-Lipschitz

## Premises recorded before opening Lean or challenges

All seven assigned notes have `sources: []` and explicitly identify the material as project definitions or lemmas. There is therefore no printed source theorem whose premises can honestly be reconstructed. Under plan.md section 7 (project lemmas), the following is an independent mathematical specification recorded before reading the statement or implementation, not a quotation attributed to an unavailable source.

For every two joint laws μ,ν in P₂(E×F) with the Euclidean product norm, each marginal map contracts W₂ by a factor at most 1. For every pair of jointly defined square-integrable random variables X,Y, the marginals of their joint law are their individual laws. Independence is unnecessary. Constants are exactly 1 and independent of dimensions and probability laws.

Citation check: the shared `literature/` collection contains neither the Villani book nor the Carmona–Delarue books informally mentioned in this group of notes. `bibliography/mfgv10_nn.bib` contains `Villani2008`, `Villanithebook`, and `carmona2018probabilistic`; bibliography entries do not verify passages. No source-specific standing assumptions are inferred from those informal references.

## Verdict and correspondence

Verdict: PASS

The two contractions and the two pair-law identities are faithful project lemmas. The informal Villani 2009, Chapter 6 attribution cannot be verified in the local holdings; no passage from it is presumed. The independent proof below suffices under the project-lemma ruling and does not certify that bibliographic locus.

The declarations are `lean/AnalysisBase/Transport/LawOfL2.lean:218`, `:228`, `:186`, and `:202`. Each signature agrees with its challenge in `Challenges/AnalysisBase/Transport/LawOfL2.lean:89`, `:98`, `:69`, and `:79`, respectively, after whitespace normalization. The challenge imports only Mathlib and the law Spec. The note's reference to joint laws means pairLaw with both MemLp premises, as supplied by the linked definition note; it does not assert an off-domain identity for safePairLaw.

## Binder inventory

Ω, its sigma algebra, P, its probability instance, X,Y,hX,hY occur only in the two identities. All E,F rows occur in all four declarations. The pair μ,ν is bound inside LipschitzWith, so these rows also record the quantifiers hidden by that predicate.

| Binder or hypothesis | Classification | Scope and mathematical meaning |
|---|---|---|
| `Ω : Type*` | typing | Underlying sample set; universally quantified. |
| `MeasurableSpace Ω` | ruled (plan.md section 7, project lemmas) | Arbitrary sigma algebra; no standard Borel condition on Ω. |
| `P : Measure Ω` | ruled (plan.md section 7, project lemmas) | Universally quantified underlying measure. |
| `IsProbabilityMeasure P` | ruled (plan.md section 7, project lemmas) | Mass one, where present; its `measure_univ` field is P(univ)=1. |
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
| `μ : WassersteinSpace 2 (WithLp 2 (E × F))` | ruled (plan.md section 7, project lemmas) | First universally quantified joint law inside each LipschitzWith conclusion. |
| `ν : WassersteinSpace 2 (WithLp 2 (E × F))` | ruled (plan.md section 7, project lemmas) | Second universally quantified joint law inside each LipschitzWith conclusion. |
| `X : Ω → E` | ruled (plan.md section 7, project lemmas) | Input of both pair-law marginal identities. |
| `Y : Ω → F` | ruled (plan.md section 7, project lemmas) | Input of both pair-law marginal identities. |
| `hX : MemLp X 2 P` | ruled (plan.md section 7, project lemmas) | Square integrability for the first component. |
| `hY : MemLp Y 2 P` | ruled (plan.md section 7, project lemmas) | Square integrability for the second component. |
| `WithLp 2 (E × F)`: first coordinate in E | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Actual Euclidean-product component. |
| `WithLp 2 (E × F)`: second coordinate in F | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Actual Euclidean-product component. |
| `fact_one_le_two.out : 1 ≤ (2 : ℝ≥0∞)` | typing | Proved arithmetic instance, not a theorem assumed as a field. |
| `MemLp f 2 P`: a.e. strong measurability | ruled (plan.md section 7, project lemmas) | Included through the definition of eLpNorm, which is infinity when this fails. |
| `MemLp f 2 P`: finite eLpNorm | ruled (plan.md section 7, project lemmas) | At exponent 2 this gives a genuinely integrable squared norm. |
| `WassersteinSpace 2 T`: underlying `ProbabilityMeasure T` | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | For every target T used here; the measure and mass-one proof are bundled. |
| `ProbabilityMeasure T`: mass-one proof | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Its underlying measure has total mass one; this is the only probability subtype property. |
| `WassersteinSpace 2 T`: `HasFiniteMoment 2` proof | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Exactly finite second moment; no extra regularity, support, or attainment assumption. |
| `HasFiniteMoment`: basepoint `x : T` | ruled (plan.md section 14, measure theory and target spaces) | Existential, not a prescribed center. Equivalent to using zero in a normed group under a finite measure. |
| `HasFiniteMoment`: `MemLp (edist x ·) 2 μ` | ruled (plan.md section 7, project lemmas) | Finite square-distance moment, including measurability; all distances are finite here. |

## Independent proof and justified generality

Let π be any coupling of two joint laws μ,ν on E×₂F. Push π forward by taking the first coordinate in each copy. The resulting measure couples the first marginals. Its squared cost is no larger than the original cost because the first coordinate projection is 1-Lipschitz. Taking infima proves W₂(marginalFst μ,marginalFst ν) ≤ W₂(μ,ν). The same proof with second coordinates gives the other inequality. No independence, product-law structure, density or Monge map is required. One can use an optimal π here, but taking infima already proves the estimate, so attainment is not an implicit hypothesis.

For jointly defined X,Y in L², pushforward composition gives pr₁#((X,Y)#P)=X#P and pr₂#((X,Y)#P)=Y#P. A.e. strong measurability supplies the a.e. measurability needed for this identity even if the functions are not everywhere measurable. Extensionality of the Wasserstein subtype turns these measure equalities into the two Lean conclusions.

Only normed-group operations, the Euclidean product metric and Borel measurability are used. Scalar multiplication is unnecessary, so the NormedAddCommGroup signatures are justified by plan.md section 14; the note's complete separable normed spaces are covered. This generality serves exactly the state/control joint-law use stated in the note. Each contraction constant is 1, independent of P, laws, variables and dimension. There are no existential constants or witnesses whose dependence could be hidden.

## Definitions, nonvacuity and junk-value checks

marginalFst and marginalSnd use the actual coordinate pushforwards via TauCeti.WassersteinSpace.map, whose coe_map theorem fixes the underlying measure. pairLaw is the law of WithLp.toLp 2 (X,Y), not the product of individual laws. lawOfFun's Classical.choose selects a uniquely determined measure bundle, not an arbitrary law. No local structure contains the conclusion as an assumed field. WassersteinSpace has only the underlying probability and finite-moment property listed above.

For E=F=ℝ, compare δ_(0,0) and δ_(1,0): the first-marginal estimate is sharp with distance 1, while the second distance is 0. For X=Y a Bernoulli variable on a two-point probability space, the joint law is correlated but both marginal identities hold. Thus no richness or independence hypothesis is missing. Constant pairs give immediate additional witnesses.

The Lipschitz predicates use extended distances, while the note writes real W₂ distances; finite second moments ensure these are equivalent formulations. In particular toReal is not mapping infinity to zero. The law and pair inputs are a.e. measurable, preventing an invalid pushforward fallback. An off-domain safePairLaw could fail the analogous marginal identity (X=1 and Y(t)=t^(−1/2) on (0,1)); this is excluded by hY, so it is not a counterexample to the stated result.

No integral of a nonintegrable function, derivative default, division by zero, compact-support claim, scalar-duality identification or weak-L¹ compactness assertion is used. Vector targets have the stated metric/Borel properties. All four targets express the advertised operations on all P₂ laws or all L² pairs, not restricted test cases. The scope is expressly p=2, with no claim to a missing all-p endpoint.

## Mechanical checks and limits

`mfg.py coherence` was run without `--write`. No note-specific mechanical warning was emitted. It emitted no argument-free Prop/disguised-theorem warning for any of the audited declarations. The global failure was only `docs/ledger.csv is out of date`; the informational count was 401 upstream declarations lacking notes. These record issues are not mathematical hypotheses and were not repaired. This audit inspected statements, definitions, proofs and the pinned dependency sources; it did not run a fresh build, kernel replay, or challenge checker. No other comparison or seeded-test expectation was read.

Form validation: the required `mfg.py audit-form` invocation accepted all seven comparisons, including this one. No audit record was created.
