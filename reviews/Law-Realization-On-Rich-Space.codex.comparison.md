# Fidelity comparison: Law-Realization-On-Rich-Space

## Premises recorded before opening Lean or challenges

All seven assigned notes have `sources: []` and explicitly identify the material as project definitions or lemmas. There is therefore no printed source theorem whose premises can honestly be reconstructed. Under plan.md section 7 (project lemmas), the following is an independent mathematical specification recorded before reading the statement or implementation, not a quotation attributed to an unavailable source.

For every probability space admitting a measurable uniform [0,1] random variable, every probability law on a nonempty standard Borel target can be realized by a measurable random variable on that same space. For every P₂ law on a complete separable normed target, this realization has finite second moment. The realizing function may depend on the probability law, the underlying space, and a chosen uniform random variable.

Citation check: the shared `literature/` collection contains neither the Villani book nor the Carmona–Delarue books informally mentioned in this group of notes. `bibliography/mfgv10_nn.bib` contains `Villani2008`, `Villanithebook`, and `carmona2018probabilistic`; bibliography entries do not verify passages. No source-specific standing assumptions are inferred from those informal references.

## Verdict and correspondence

Verdict: PASS

Both the general standard Borel realization and the L² realization are stated in full. They are project lemmas, not claimed transcriptions of a specified printed source. The declarations are `lean/AnalysisBase/Transport/RichSpace.lean:78` and `:95`; their signatures match `Challenges/AnalysisBase/Transport/RichSpace.lean:29` and `:37` exactly after whitespace normalization. That challenge imports only Mathlib and the two Spec modules.

## Binder inventory

The probability instance on P and all E-related rows occur only in exists_memLp_lawOfFun_eq. The standard Borel theorem needs Ω, its sigma algebra, P, hP, G, its sigma algebra, StandardBorelSpace G, μ and its probability instance; it does not assume IsProbabilityMeasure P separately. Richness itself forces that fact.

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
| `hP : IsRichSpace P` | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Both theorems; expanded below. |
| `G : Type*` | typing | Universal target carrier in exists_measurable_map_eq. |
| `MeasurableSpace G` | typing | Sigma algebra of the general target. |
| `StandardBorelSpace G` | ruled (plan.md section 7, project lemmas) | Exactly the stated standard Borel assumption, not a normed or finite-dimensional restriction. |
| `μ : Measure G` | ruled (plan.md section 7, project lemmas) | Every probability law on the general target. |
| `IsProbabilityMeasure μ` | ruled (plan.md section 7, project lemmas) | Its measure_univ field says μ(G)=1; also implies Nonempty G. |
| `μ : WassersteinSpace 2 E` | ruled (plan.md section 7, project lemmas) | Every finite-second-moment law in the L² theorem. |
| `X : Ω → G` | ruled (plan.md section 7, project lemmas) | Existential output of the general theorem. |
| `Measurable X` | ruled (plan.md section 7, project lemmas) | First conjunct of that output, with actual measurability. |
| `P.map X = μ` | ruled (plan.md section 7, project lemmas) | Second conjunct, exact realization of the prescribed measure. |
| `X : Ω → E` | ruled (plan.md section 7, project lemmas) | Existential output of the L² theorem. |
| `hX : MemLp X 2 P` | ruled (plan.md section 7, project lemmas) | Existential evidence, not an additional input assumption. |
| `lawOfFun P X hX = μ` | ruled (plan.md section 7, project lemmas) | Exact output law equality, not just an approximation. |
| `IsRichSpace P`: witness `Γ : Ω → ℝ` | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Existential witness inside the project predicate, after P. |
| `IsRichSpace P`: `Measurable Γ` | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Actual measurability, not an unconditional pushforward convention. |
| `IsRichSpace P`: `P.map Γ = volume.restrict (Icc 0 1)` | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Uniform law on the unit interval; no realization theorem hidden in the definition. |
| `MemLp f 2 P`: a.e. strong measurability | ruled (plan.md section 7, project lemmas) | Included through the definition of eLpNorm, which is infinity when this fails. |
| `MemLp f 2 P`: finite eLpNorm | ruled (plan.md section 7, project lemmas) | At exponent 2 this gives a genuinely integrable squared norm. |
| `WassersteinSpace 2 T`: underlying `ProbabilityMeasure T` | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | For every target T used here; the measure and mass-one proof are bundled. |
| `ProbabilityMeasure T`: mass-one proof | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Its underlying measure has total mass one; this is the only probability subtype property. |
| `WassersteinSpace 2 T`: `HasFiniteMoment 2` proof | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Exactly finite second moment; no extra regularity, support, or attainment assumption. |
| `HasFiniteMoment`: basepoint `x : T` | ruled (plan.md section 14, measure theory and target spaces) | Existential, not a prescribed center. Equivalent to using zero in a normed group under a finite measure. |
| `HasFiniteMoment`: `MemLp (edist x ·) 2 μ` | ruled (plan.md section 7, project lemmas) | Finite square-distance moment, including measurability; all distances are finite here. |

## Independent proof and quantifier check

Fix P and a witnessing Γ for hP. A probability measure μ on G makes G nonempty. The standard Borel representation theorem gives a measurable f:[0,1]→G with f#Leb=μ. Composing with Γ after measurable clamping/projection to [0,1] gives a measurable X on all of Ω. Since Γ has the uniform law, projection changes neither that distribution nor the result: X#P=μ. No standard Borel condition on Ω is necessary.

This upstream result is present with the required hypotheses in `.lake/packages/mathlib/Mathlib/Probability/Kernel/Representation.lean:125`. Its ambient Nonempty G hypothesis is derived from μ being a probability, as the implementation does, not added to the challenge. The interval projection identity is proved in `lean/AnalysisBase/Transport/RichSpace.lean:43`; it handles values of Γ outside the interval on a null set without a missing pointwise range assumption.

For the second theorem, completeness and separability make the normed metric target Polish and hence standard Borel. Apply the first realization to the underlying probability measure of μ. The moment transport identity gives ∫‖X‖² dP = ∫‖x‖² dμ < ∞. Measurability into a second-countable metric space implies a.e. strong measurability, hence MemLp. Subtype injectivity and lawOfFun_toMeasure then give equality of the Wasserstein laws.

Normed additive groups are enough for this proof: one needs a distinguished zero, a metric given by ‖x−y‖, and the Borel/Polish structure, not scalar multiplication. This is the justified section 14 generality, with the note's L² lifting application. The L² conclusion need only return a MemLp representative; the first theorem and the actual construction yield a measurable one as well. The note does not demand a canonical or jointly measurable choice as μ varies, and Lean does not claim either.

Witness X may depend on Ω, P, hP (in particular its chosen Γ), the target and μ. The proof hX is irrelevant to the resulting law. No uniform constant, deterministic formula independent of μ, or preservation of a previously specified random variable is required. All quantifiers are in the proper order: for every prescribed law, there exists a realization on the same Ω.

## Definitions, nonvacuity and traps

The IsRichSpace body has only a measurable uniform witness and its pushforward equality; it does not bundle surjectivity. WassersteinSpace carries exactly a probability law and finite second moment. Choosing lawOfFun cannot change the measure, and choice of a representation of μ cannot change that prescribed law.

Take Ω=ℝ with restricted Lebesgue measure on [0,1], Γ=id, E=ℝ and μ=δ_a. The constant X=a realizes μ and is in L². Taking μ uniform on [0,1] gives a nonconstant example. Empty G admits no probability measure, so there is no missing Nonempty hypothesis or fictitious realization on an empty target. Richness rules out atomic one-point P, as it should.

All moment integrals are finite before being used as real integrals; the relevant integrands are scalar squared norms. There is no integral-zero default, division by zero or fderiv convention. The result is onto all P₂, not only Dirac measures or a dense subset, and the general theorem includes every standard Borel probability law without moment assumptions. No p=∞ claim is made by this expressly L² note. Compact support, duality and L¹ weak compactness issues do not occur; target-space structure is explicitly sufficient.

## Mechanical checks and limits

`mfg.py coherence` was run without `--write`. The note is reported proved while TRANSPORT-RICH-SPACE-REALIZATION remains claimed. The other warning concerns the claimed task for L2-Law-Wasserstein-Stability. Both are task bookkeeping, not hidden assumptions. It emitted no argument-free Prop/disguised-theorem warning for any of the audited declarations. The global failure was only `docs/ledger.csv is out of date`; the informational count was 401 upstream declarations lacking notes. These record issues are not mathematical hypotheses and were not repaired. This audit inspected statements, definitions, proofs and the pinned dependency sources; it did not run a fresh build, kernel replay, or challenge checker. No other comparison or seeded-test expectation was read.

Form validation: the required `mfg.py audit-form` invocation accepted all seven comparisons, including this one. No audit record was created.
