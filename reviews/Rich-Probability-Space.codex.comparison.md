# Fidelity comparison: Rich-Probability-Space

## Premises recorded before opening Lean or challenges

All seven assigned notes have `sources: []` and explicitly identify the material as project definitions or lemmas. There is therefore no printed source theorem whose premises can honestly be reconstructed. Under plan.md section 7 (project lemmas), the following is an independent mathematical specification recorded before reading the statement or implementation, not a quotation attributed to an unavailable source.

The intended project property of a measurable space Ω with measure P is existence of a measurable Γ:Ω→ℝ with pushforward equal to Lebesgue measure restricted to [0,1]. Existence is quantified after P. A uniform random variable is a witness, not a prescribed canonical choice. Equality of total mass forces P(Ω)=1. This is a property of the measure, not an assumption of all subsequent realization conclusions.

Citation check: the shared `literature/` collection contains neither the Villani book nor the Carmona–Delarue books informally mentioned in this group of notes. `bibliography/mfgv10_nn.bib` contains `Villani2008`, `Villanithebook`, and `carmona2018probabilistic`; bibliography entries do not verify passages. No source-specific standing assumptions are inferred from those informal references.

## Verdict and correspondence

Verdict: PASS

The definition in `lean/AnalysisBase/Spec/Transport/RichSpace.lean:26` is exactly the existential condition stated by the note. There is no challenge or printed-source theorem claimed. It does not assume realizability of arbitrary laws or of optimal plans as a hidden field.

## Binder inventory

`IsRichSpace` is a predicate rather than a Lean structure. The table nevertheless expands all three parts of its existential body, as required for checking hidden hypotheses.

| Binder or hypothesis | Classification | Scope and mathematical meaning |
|---|---|---|
| `Ω : Type*` | typing | Universally quantified sample set. |
| `MeasurableSpace Ω` | ruled (plan.md section 7, project lemmas) | Underlying sigma algebra. |
| `P : Measure Ω` | ruled (plan.md section 7, project lemmas) | Universally quantified measure; probability is a consequence, not an input instance. |
| `IsRichSpace P`: witness `Γ : Ω → ℝ` | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Existential witness inside the project predicate, after P. |
| `IsRichSpace P`: `Measurable Γ` | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Actual measurability, not an unconditional pushforward convention. |
| `IsRichSpace P`: `P.map Γ = volume.restrict (Icc 0 1)` | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Uniform law on the unit interval; no realization theorem hidden in the definition. |

## Separate definition verdicts

- Body: PASS. It asserts ∃Γ, Measurable Γ ∧ P.map Γ = Lebesgue restricted to the closed unit interval.
- Carrier/type: PASS. It is a Prop depending on the arbitrary measure P and measurable sample space, not a nullary claim and not a structure bundling an entire realization theorem.
- Independence of representatives: PASS. No quotient or representative is supplied as input. The property depends only on P and the fixed sigma algebra. Replacing a measurable witnessing Γ by an a.e.-equal measurable function preserves its law; an arbitrary nonmeasurable representative need not itself be a witness, and no such invariance is claimed.
- Characterization: PASS. Unfolding gives both directions of the exact uniform-variable condition. Merely having a nonatomic target law, or a zero-valued fallback, cannot satisfy the equality by default.
- Arbitrary choice: PASS. The definition existentially asks for a witness and selects none. It has no Classical.choose and no fallback. Later proofs may choose any witnessing uniform variable.

## Independent mathematical checks

For measurable Γ, evaluating the pushforward equality at ℝ gives P(Ω)=Leb([0,1])=1. Hence probability mass is forced; no separate IsProbabilityMeasure P assumption is necessary to define richness. As a witness, take Ω=ℝ, P=volume.restrict [0,1] and Γ=id. Identity is measurable and its pushforward is P. The closed endpoints have measure zero, and this interval has length exactly one, so no missing normalization or degenerate interval is concealed.

For a countercheck, a one-point probability space is not rich: every map has a Dirac law and cannot have the uniform law. More generally, an atom of positive mass would have an essentially constant real-valued image, yielding an atom in the pushforward, contrary to uniformity. On an atomless standard Borel probability space, repeated measurable bisection into equal-mass pieces supplies binary digits of a measurable uniform variable. Endpoint binary ambiguities are null. Thus the note's descriptive atomlessness comment is compatible with its precise defining condition; no equivalence with a stronger product decomposition of Ω is assumed.

The note says the theorems assume probability separately. More precisely, the two L² realization statements do so; `IsRichSpace.exists_measurable_map_eq` does not need the redundant instance. The mass argument above explains this harmless distinction. Richness supplies an actual uniform random variable, not a formal assumption that all requested theorems already hold.

All witness dependence is existential after P; no universal Γ works for all P. No integral, division, norm default, or derivative is involved. The definition is standard-readable and sufficient for the advertised realizations by composition. The listed functional-analysis traps do not apply.

## Mechanical checks and limits

`mfg.py coherence` was run without `--write`. No note-specific mechanical warning was emitted. It emitted no argument-free Prop/disguised-theorem warning for any of the audited declarations. The global failure was only `docs/ledger.csv is out of date`; the informational count was 401 upstream declarations lacking notes. These record issues are not mathematical hypotheses and were not repaired. This audit inspected statements, definitions, proofs and the pinned dependency sources; it did not run a fresh build, kernel replay, or challenge checker. No other comparison or seeded-test expectation was read.

Form validation: the required `mfg.py audit-form` invocation accepted all seven comparisons, including this one. No audit record was created.
