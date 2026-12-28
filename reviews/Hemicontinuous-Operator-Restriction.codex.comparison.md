# Fidelity comparison: Hemicontinuous-Operator-Restriction

Auditor: codex (OpenAI), 2026-12-05.

## Premises and quantifiers

The note has `sources: []` and explicitly says no source prints this result. There are therefore no external source premises or standing conventions to reconstruct; this is a project lemma under plan.md section 7, Restricted statements and project lemmas.

For every real normed space X, subsets Dprime contained in D, and total dual-valued A hemicontinuous on D, hemicontinuity persists on Dprime. The convention tests all directions and all segments with endpoints in the set, regardless of whether their interiors lie in the set.

Process limitation: the initial full note read exposed its generated Lean signature before this premises reconstruction was written. This reconstruction precedes inspection of the actual implementation and challenge, but is not a pristine blind source-first audit. No other system's comparison or seeded fixture was read.

## Binder and hypothesis inventory

Mathematical parameters of these explicitly source-free project lemmas are classified under the section 7 ruling, not attributed to a nonexistent printed source. Expanded predicate rows apply at every occurrence, including the conclusion.

| Binder or hypothesis | Classification |
|---|---|
| X : Type u; arbitrary real normed-space carrier | ruled (plan.md section 7, project-lemma ruling) |
| [NormedAddCommGroup X] | ruled (plan.md section 7, project-lemma ruling) |
| [NormedSpace ℝ X] | ruled (plan.md section 7, project-lemma ruling) |
| Universe u | typing |
| D : Set X | ruled (plan.md section 7, project-lemma ruling) |
| D' : Set X | ruled (plan.md section 7, project-lemma ruling) |
| A : X → StrongDual ℝ X | ruled (plan.md section 7, project-lemma ruling) |
| hA : IsHemicontinuousOperator D A | ruled (plan.md section 7, project-lemma ruling) |
| h : D' ⊆ D, universally over points of D' | ruled (plan.md section 7, project-lemma ruling) |
| IsHemicontinuousOperator: u : X, universally quantified | ruled (plan.md section 7, project-lemma ruling) |
| IsHemicontinuousOperator: u ∈ D (or K) | ruled (plan.md section 7, project-lemma ruling) |
| IsHemicontinuousOperator: v : X, universally quantified | ruled (plan.md section 7, project-lemma ruling) |
| IsHemicontinuousOperator: v ∈ D (or K) | ruled (plan.md section 7, project-lemma ruling) |
| IsHemicontinuousOperator: w : X, arbitrary duality test direction | ruled (plan.md section 7, project-lemma ruling) |
| IsHemicontinuousOperator: t : ℝ and continuity on the closed interval [0,1] | ruled (plan.md section 7, project-lemma ruling) |

## Source, note and Lean comparison

This is a tagged, source-free project lemma. The prose, `OperatorCalculus.lean` implementation and challenge all use subset inclusion in the correct direction and leave A a total map. The Fidelity paragraph correctly states that D and D′ need not be convex and segment interiors can leave either set. It is restriction of a predicate on endpoints, not construction of a partial operator whose value might be undefined off D′.

The definitions in `lean/AnalysisBase/Spec/Monotone/Basic.lean` are ordinary predicates, not opaque bundles. Monotonicity means nonnegativity of the pairing of differences at every pair of domain points. Coercivity means existence of a domain base point and divergence of that difference pairing divided by the norm at infinity within the domain. Hemicontinuity tests every direction along each endpoint segment on [0,1]. Only the predicates used in this statement are relevant; no additional fields are hidden.

For these supporting definitions: body PASS; carrier/type PASS (total maps into the actual continuous real dual); representative independence PASS (no quotient representatives involved); characterization PASS for the explicitly stated project conventions; arbitrary-choice independence PASS (no fallback or `Classical.choose` in their bodies). Coercivity has an existential witness, not a definition that chooses one.

As an additional provenance check, the linked definition notes cite `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Definition `def:prelim`, lines 784–795. It assumes a reflexive Banach space and a convex operator domain; (a) quantifies all pairs of domain points, (b) chooses one domain base point for the norm-at-infinity limit, and (c) quantifies both domain endpoints and every direction in X. The project predicates retain those formulas, extend to total operators, and omit reflexivity/convexity where unnecessary. Section 14 permits the normed-space setting; the proof below works there without those assumptions. On nonconvex sets hemicontinuity deliberately controls values on the entire segment, as the current target note explicitly explains. These observations check dependency semantics, not a claim that the paper prints the present project lemma.

## Independent proof and witness dependence

For any u,v in D′ and any w in X, subset inclusion puts both endpoints in D. Apply the original hemicontinuity hypothesis to these same endpoints and w. The scalar function and the whole interval [0,1] are unchanged, so its continuity is exactly the desired conclusion. No existential witness or constant is introduced. This also proves that reflexivity, completeness and convexity from the definition's source setting are unnecessary for this project lemma.

## Vacuity, junk values, readability and target strength

The zero operator on X=ℝ with D=ℝ and any D′ supplies nonempty examples. For D′ empty the universal assertion is correctly vacuous; no existence is claimed. Endpoints t=0 and t=1 are included by ContinuousOn on Icc. There is no division, integral, derivative or arbitrary extension operation. The totality of A is explicit and prevents off-domain junk values. The result is exactly the restriction helper announced by its title. The compact-support, L∞-duality and L¹ compactness traps are absent.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 for three global freshness problems: built book edition, built status edition, and docs/ledger.csv. It also warned about five unrelated open paper tasks (FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, GPSM16-Lemma-Parameters), and reported 422 upstream declarations without notes. None was a warning for this statement. No zero-argument Prop warning was printed for its closure. The relevant local definitions were also inspected directly; none hides an assumed fixed theorem. This is a statement/fidelity review, not a fresh compilation or kernel replay. No generated record was changed.

Verdict: PASS

The mathematical statement, note and inspected Lean agree under the declared project conventions; the proof sketch establishes the project lemma. This verdict has the source-first process limitation disclosed above.
