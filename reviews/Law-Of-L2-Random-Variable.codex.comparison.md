# Fidelity comparison: Law-Of-L2-Random-Variable

## Premises recorded before opening Lean or challenges

All seven assigned notes have `sources: []` and explicitly identify the material as project definitions or lemmas. There is therefore no printed source theorem whose premises can honestly be reconstructed. Under plan.md section 7 (project lemmas), the following is an independent mathematical specification recorded before reading the statement or implementation, not a quotation attributed to an unavailable source.

For every probability space (Ω,P), a square-integrable strongly measurable X into a complete separable real normed space E has a uniquely determined pushforward probability law in P₂(E). This must descend to almost-everywhere equivalence classes. Pairs use the Euclidean product norm, with finite second moment following from the two component moments. An explicitly declared extension outside L² may use δ₀, but must not claim to be the original pushforward there.

Citation check: the shared `literature/` collection contains neither the Villani book nor the Carmona–Delarue books informally mentioned in this group of notes. `bibliography/mfgv10_nn.bib` contains `Villani2008`, `Villanithebook`, and `carmona2018probabilistic`; bibliography entries do not verify passages. No source-specific standing assumptions are inferred from those informal references.

## Verdict and correspondence

Verdict: PASS

These are project definitions, with a genuine L² pairing lemma. The note describes their domains and their fallback behavior accurately. There is no printed source to compare verbatim. `docs/SPEC_CHANGES.md` records their introduction on 19 December 2026; it is a definition-design record, not a claim that an earlier audit approved them.

The definitions and helper are in `lean/AnalysisBase/Spec/Transport/Law.lean:44`, `:65`, `:71`, `:76`, `:81`, `:87`, and `:93`. No challenge is claimed for this definition note. The body of every assigned declaration was inspected.

## Binder inventory

Rows describe every occurrence, with scope given in the last column. Ω and P do not occur in diracZeroLaw. F and its instances occur only in pair constructions. `memLp_toLp_pair` takes arbitrary P, needs no probability instance, and explicitly omits target measurable/Borel/countability instances; these are genuinely unnecessary for that stronger helper. No completeness or second countability of E is assumed.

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
| `F : Type*` | typing | Universally quantified target carrier. |
| `NormedAddCommGroup F` | ruled (plan.md section 14, measure theory and target spaces) | Normed additive group; scalar multiplication is unnecessary. See the independent proof below. |
| `MeasurableSpace F` | typing | Measurable structure on the target. |
| `BorelSpace F` | ruled (plan.md section 7, project lemmas) | That measurable structure equals the Borel sigma algebra. |
| `SecondCountableTopology F` | ruled (plan.md section 7, project lemmas) | Only pairLaw and safePairLaw: the product Borel structure. The note states this assumption explicitly. |
| `X : Ω → E` | ruled (plan.md section 7, project lemmas) | Universal random variable; arbitrary in safeLaw/safePairLaw. |
| `Y : Ω → F` | ruled (plan.md section 7, project lemmas) | Universal second variable in pairLaw/safePairLaw and the pairing lemma. |
| `hX : MemLp X 2 P` | ruled (plan.md section 7, project lemmas) | lawOfFun, pairLaw, and memLp_toLp_pair only. |
| `hY : MemLp Y 2 P` | ruled (plan.md section 7, project lemmas) | pairLaw and memLp_toLp_pair only. |
| `θ : Lp E 2 P` | ruled (plan.md section 7, project lemmas) | lawOfLp input, an a.e. class with finite second moment. |
| `Lp`: underlying `AEEqFun` | ruled (plan.md section 7, project lemmas) | Carries a.e. strong measurability modulo a.e. equality. |
| `Lp`: finite eLpNorm membership | ruled (plan.md section 7, project lemmas) | Square-integrability of its representative. |
| `safeLaw`: decision on `MemLp X 2 P` | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | A proved-domain branch and an explicitly stipulated fallback branch. |
| `safePairLaw`: decision on `MemLp X 2 P ∧ MemLp Y 2 P` | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Both inputs must lie in L²; the conjunction contains no extra property. |
| `WithLp 2 (E × F)`: first coordinate in E | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Underlying product component, not a function-space quotient. |
| `WithLp 2 (E × F)`: second coordinate in F | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Underlying product component; Euclidean product norm. |
| `MemLp f 2 P`: a.e. strong measurability | ruled (plan.md section 7, project lemmas) | Included through the definition of eLpNorm, which is infinity when this fails. |
| `MemLp f 2 P`: finite eLpNorm | ruled (plan.md section 7, project lemmas) | At exponent 2 this gives a genuinely integrable squared norm. |
| `WassersteinSpace 2 T`: underlying `ProbabilityMeasure T` | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | For every target T used here; the measure and mass-one proof are bundled. |
| `ProbabilityMeasure T`: mass-one proof | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Its underlying measure has total mass one; this is the only probability subtype property. |
| `WassersteinSpace 2 T`: `HasFiniteMoment 2` proof | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Exactly finite second moment; no extra regularity, support, or attainment assumption. |
| `HasFiniteMoment`: basepoint `x : T` | ruled (plan.md section 14, measure theory and target spaces) | Existential, not a prescribed center. Equivalent to using zero in a normed group under a finite measure. |
| `HasFiniteMoment`: `MemLp (edist x ·) 2 μ` | ruled (plan.md section 7, project lemmas) | Finite square-distance moment, including measurability; all distances are finite here. |

## Separate definition verdicts

| Definition | Body | Carrier/type | Representatives | Characterization | Arbitrary choice |
|---|---|---|---|---|---|
| lawOfFun | PASS: chooses a bundle with measure P.map X | PASS: P₂(E) | PASS: a.e.-invariant | PASS: equality of underlying measures determines it uniquely | PASS: Classical.choose has a unique observable value |
| lawOfLp | PASS: lawOfFun of the Lp representative | PASS: L²(P;E) → P₂(E) | PASS: all representatives give the same law | PASS: exactly the pushforward of any representative | PASS: representative choice disappears in the law |
| pairLaw | PASS: law of the actual pair | PASS: P₂(WithLp 2 (E × F)) | PASS: a.e. equality of each component suffices | PASS: genuine joint distribution, not product of marginals | PASS: inherits only unique-law choice |
| diracZeroLaw | PASS: Dirac measure at zero | PASS: mass one and finite second moment | PASS: no quotient representative involved | PASS: exactly δ₀ | PASS: zero is explicitly stipulated |
| safeLaw | PASS: correct L² branch and δ₀ otherwise | PASS: total function into P₂(E) | PASS: MemLp and the law are a.e.-invariant | PASS: precisely the stated extension | PASS: fallback is arbitrary in design, fixed in the definition |
| safePairLaw | PASS: conjunction of both MemLp predicates | PASS: total joint-law-valued function | PASS: both branch selection and value are a.e.-invariant | PASS: precisely the stated joint extension | PASS: explicit δ_(0,0) off domain |

## Independent proof and representation analysis

For hX:MemLp X 2 P, X is a.e. strongly measurable and therefore a.e. measurable for the Borel structure. Its pushforward is a probability measure. The identity ∫‖x‖² d(P.map X)=∫‖X‖² dP makes the second moment finite. This proves existence of the bundle chosen by lawOfFun. TauCeti's `exists_coe_eq_map_of_memLp` in `.lake/packages/TauCeti/TauCeti/MeasureTheory/OptimalTransport/Wasserstein/Pushforward.lean:155` proves precisely that existence, and `lawOfFun_toMeasure` in `lean/AnalysisBase/Transport/LawOfL2.lean:45` is its choose-spec equality. `WassersteinSpace` is a subtype of probability measures, not a set of couplings or representatives with extra data. Its underlying measure determines it. Proof irrelevance also removes any dependence on the supplied hX.

For two functions, continuous pairing preserves a.e. strong measurability; the squared norm is the sum of the two squared norms. That sum is integrable under any measure P, proving memLp_toLp_pair without probability or completeness assumptions. The second-countability hypothesis on F in pairLaw supports the intended product Borel sigma algebra; it is stated in the note, not hidden. Pairing never assumes independence. Passing to a.e. classes is justified by pushforward congruence; the implementation also contains `pairLaw_congr_ae` and `lawOfLp_toLp` at `lean/AnalysisBase/Transport/LawOfL2.lean:267` and `:276`.

The same proofs work in normed additive groups because no scalar multiplication is used. This is the justified generality of plan.md section 14. For the pairing lemma, arbitrary measures are also allowed by that section: finiteness of both individual squared integrals is enough. The application remains the joint state/control L² law, and no extra abstract algebra obscures the statement.

## Fallback, nonvacuity and known traps

The two total functions are not asserted to remain genuine laws outside L². For example, on (0,1) with Lebesgue measure, X(t)=t^(−1/2) has divergent second moment; safeLaw X is δ₀, not its distribution. If instead X=1 and Y(t)=t^(−1/2), safePairLaw(X,Y)=δ_(0,0), whose first marginal differs from law(X)=δ₁. This does not refute this note: it explicitly assigns the joint fallback whenever either component fails L², and the marginal identity elsewhere concerns pairLaw with both MemLp proofs. It does show why off-domain marginal identities or a global interpretation of “law” would be wrong.

The Fidelity sentence “no result depends on it” must be understood as the in-domain stability and realization results: the definitional off-domain equality naturally names the chosen δ₀. Changing the fallback changes off-domain values. This qualification is already enforced by the Statement and the advertised theorem hypotheses, so it does not change the audited contract.

Constant zero maps on a one-point probability space give law δ₀, and constant one gives δ₁ over ℝ. The type is inhabited without a hidden finite-dimensionality condition. The real squared norm is integrable before any integral formula is used; MemLp includes a.e. strong measurability in the current dependency. There are no derivative defaults or division issues. These definitions claim only p=2, with a stated L² application; no assertion about all exponents is weakened. The helper has no arbitrary constant or existential witness. Compact support, L∞ duality and weak L¹ compactness traps do not arise.

## Mechanical checks and limits

`mfg.py coherence` was run without `--write`. No note-specific mechanical warning was emitted. It emitted no argument-free Prop/disguised-theorem warning for any of the audited declarations. The global failure was only `docs/ledger.csv is out of date`; the informational count was 401 upstream declarations lacking notes. These record issues are not mathematical hypotheses and were not repaired. This audit inspected statements, definitions, proofs and the pinned dependency sources; it did not run a fresh build, kernel replay, or challenge checker. No other comparison or seeded-test expectation was read.

Form validation: the required `mfg.py audit-form` invocation accepted all seven comparisons, including this one. No audit record was created.
