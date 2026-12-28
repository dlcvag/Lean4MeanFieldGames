# Fidelity comparison: Coercive-Operator-Positive-Multiple

Auditor: codex (OpenAI), 2026-12-05.

## Premises and quantifiers

The note has `sources: []` and explicitly says no source prints this result. There are therefore no external source premises or standing conventions to reconstruct; this is a project lemma under plan.md section 7, Restricted statements and project lemmas.

For every real normed space X, subset D, total dual-valued coercive operator A on D, and strictly positive real c, cA is coercive on D. The old base point should suffice; c=0 and negative c are excluded.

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
| A : X → StrongDual ℝ X | ruled (plan.md section 7, project-lemma ruling) |
| c : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| hc : 0 < c | ruled (plan.md section 7, project-lemma ruling) |
| hA : IsCoerciveOperator D A | ruled (plan.md section 7, project-lemma ruling) |
| IsCoerciveOperator: existential base point v₀ : X | ruled (plan.md section 7, project-lemma ruling) |
| IsCoerciveOperator: v₀ ∈ D | ruled (plan.md section 7, project-lemma ruling) |
| IsCoerciveOperator: universal limit variable v : X | ruled (plan.md section 7, project-lemma ruling) |
| IsCoerciveOperator: Tendsto ((A v − A v₀)(v − v₀) / ‖v‖) along cobounded X ∩ principal D to +∞ | ruled (plan.md section 7, project-lemma ruling) |

## Source, note and Lean comparison

The tagged project lemma has no printed source. Note, implementation and `OperatorCalculus` challenge all require a strictly positive real c and conclude coercivity of the pointwise scalar multiple, with no extra regularity. This is multiplication of a dual-valued operator, not rescaling its argument.

The definitions in `lean/AnalysisBase/Spec/Monotone/Basic.lean` are ordinary predicates, not opaque bundles. Monotonicity means nonnegativity of the pairing of differences at every pair of domain points. Coercivity means existence of a domain base point and divergence of that difference pairing divided by the norm at infinity within the domain. Hemicontinuity tests every direction along each endpoint segment on [0,1]. Only the predicates used in this statement are relevant; no additional fields are hidden.

For these supporting definitions: body PASS; carrier/type PASS (total maps into the actual continuous real dual); representative independence PASS (no quotient representatives involved); characterization PASS for the explicitly stated project conventions; arbitrary-choice independence PASS (no fallback or `Classical.choose` in their bodies). Coercivity has an existential witness, not a definition that chooses one.

As an additional provenance check, the linked definition notes cite `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Definition `def:prelim`, lines 784–795. It assumes a reflexive Banach space and a convex operator domain; (a) quantifies all pairs of domain points, (b) chooses one domain base point for the norm-at-infinity limit, and (c) quantifies both domain endpoints and every direction in X. The project predicates retain those formulas, extend to total operators, and omit reflexivity/convexity where unnecessary. Section 14 permits the normed-space setting; the proof below works there without those assumptions. On nonconvex sets hemicontinuity deliberately controls values on the entire segment, as the current target note explicitly explains. These observations check dependency semantics, not a claim that the paper prints the present project lemma.

## Independent proof and witness dependence

Choose the base point v₀ of A. Linearity of evaluation shows that the normalized difference pairing for cA is c times that for A. For any threshold M the old divergence gives eventual lower bound M/c; positivity of c gives the required lower bound M. Thus the same v₀ works. The base point need not depend on c, although the divergence thresholds can. There is no uniform constant claim.

## Vacuity, junk values, readability and target strength

For X=ℝ, D=ℝ, A(x)(y)=xy and c=2, the quotient at v₀=0 is 2|x|. The excluded endpoint is genuinely necessary in this general statement: c=0 yields the zero operator on ℝ, which is not coercive at any base point; negative c yields negative divergence. Thus strict positivity is not an unjustified endpoint loss. Bounded nonempty D is intentionally the vacuous-limit case. The only division is by ‖v‖, whose zero value does not affect infinity. The result is the promised scaling helper, with no surrogate for a stronger source theorem. Compact support, derivatives, integrability, L∞ duality and L¹ compactness traps do not arise.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 for three global freshness problems: built book edition, built status edition, and docs/ledger.csv. It also warned about five unrelated open paper tasks (FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, GPSM16-Lemma-Parameters), and reported 422 upstream declarations without notes. None was a warning for this statement. No zero-argument Prop warning was printed for its closure. The relevant local definitions were also inspected directly; none hides an assumed fixed theorem. This is a statement/fidelity review, not a fresh compilation or kernel replay. No generated record was changed.

Verdict: PASS

The mathematical statement, note and inspected Lean agree under the declared project conventions; the proof sketch establishes the project lemma. This verdict has the source-first process limitation disclosed above.
