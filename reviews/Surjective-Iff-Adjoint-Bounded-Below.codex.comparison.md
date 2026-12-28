# Fidelity comparison: Surjective-Iff-Adjoint-Bounded-Below

Auditor: codex. Date: 2026-11-23.

## Source reconstruction, recorded before opening the note body or Lean

Source: Brezis (2011), §2.7, Theorem 2.20, p. 47, with §2.6's adjoint conventions, in `literature/books/foundations/Brezis2011.pdf`; bibliography key `brezisFunctionalAnalysisSobolev2010` has year 2011. E,F are real Banach spaces; for every densely defined closed linear operator A:D(A)⊂E→F, its adjoint A′ has domain D(A′)⊂F′. The source equates (a) ∀y∈F ∃x∈D(A), Ax=y; (b) ∃C∈ℝ ∀v∈D(A′), ‖v‖≤C‖A′v‖; and (c) ker A′={0} and ran A′ is norm-closed in E′. C may depend on A and the spaces, but not v. One may replace C by max(C,1), so positivity of the existential constant changes nothing. The bounded everywhere-defined case is a restriction, not the whole printed theorem: then D(A)=E and D(A′)=F′.

These source premises were recorded before examining the note body, production declaration, or challenge. The citation-bearing front matter was inspected to locate the source.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Domain universe, no mathematical restriction. |
| Universe `u_2` | typing | Codomain universe, no mathematical restriction. |
| `{E : Type u_1}` | source | Domain space. |
| `{F : Type u_2}` | source | Codomain space. |
| `[NormedAddCommGroup E]` | standing | Normed structure of the source's Banach space. |
| `[NormedSpace ℝ E]` | standing | Real scalar convention. |
| `[CompleteSpace E]` | standing | Banach assumption from §2.6. |
| `[NormedAddCommGroup F]` | standing | Normed structure of the source's Banach space. |
| `[NormedSpace ℝ F]` | standing | Real scalar convention. |
| `[CompleteSpace F]` | standing | Banach assumption from §2.6. |
| `(A : E →L[ℝ] F)` | ruled | Bounded everywhere-defined restriction, expressly identified in title, Statement and Fidelity; `plan.md` section 7, “Restricted statements and project lemmas”, owner decision of 22 November 2026. |
| `C : ℝ` existential in the lower bound | source | Constant depending on A but not v. |
| `0 < C` on that existential witness | source | Equivalent normalization of the source's bound: replace any working C by max(C,1). It is not an extra hypothesis on A. |
| `∀ v : StrongDual ℝ F` | source | All of D(A′)=F′ in the stated bounded case. |
| `∀ y : F` in `Surjective A` | source | Every target vector, in both occurrences of surjectivity. |
| `∃ x : E` in `Surjective A` | source | A preimage for each target vector. |
| `A x = y` in `Surjective A` | source | Required preimage identity. |

No project-defined bundles occur. The upstream continuous-linear-map bundle says that A is real-linear and continuous, precisely the advertised restriction; the normed-space instances impose no additional hypothesis such as finite dimension or reflexivity.

## Source, note and formal statement

The source covers densely defined closed operators. The note's title says bounded operator, the Statement specifies continuity and domain E, and Fidelity explicitly identifies the specialization. It therefore meets section 7's permission for an accurately labelled restricted theorem; it must not be counted as full coverage of the source's unbounded theorem. Bounded everywhere-defined maps are densely defined and closed, and their adjoints are defined on all F′, so the specialization is mathematically exact.

The declaration at `lean/AnalysisBase/FunctionalAnalysis/ClosedRange.lean:555` and challenge at `Challenges/AnalysisBase/FunctionalAnalysis/ClosedRange.lean:51` agree. `(P ↔ Q) ∧ (P ↔ R)` expresses equivalence of all three properties, not just an implication. Kernel equals bottom means precisely that the adjoint is injective; the final `IsClosed` uses the operator-norm topology of E′. `A.precomp ℝ` maps v to v∘A and is the Banach adjoint, not a Hilbert adjoint or an adjoint on an inappropriate primal space. The witness C occurs before ∀v and therefore cannot depend on v, matching the a priori estimate.

Independent check: surjectivity gives a uniform bound on preimages by the open mapping theorem and hence ‖v‖≤C‖A′v‖. A lower bound makes A′ injective and its range closed by completeness of F′. Conversely, the closed range theorem plus ker A′=0 gives ran A=(ker A′)⊥=F. Thus none of the three equivalent conditions has been silently assumed in the surrounding context. The zero operator ℝ→ℝ gives three false propositions and the identity gives three true propositions (C=1), demonstrating meaningful equivalence rather than a vacuous implication. If F is zero, any positive C works, still consistently.

All relevant definitions are upstream: continuous duals, composition, kernel, range and norm closure have their standard bodies and carriers; no quotient representative or arbitrary choice enters the statement. No junk integral, derivative or denominator is present. All witnesses are legitimate, with no dependence beyond E,F,A and their norms. The result does not claim scalar L∞ duality, vector-valued representation, compact-support density or weak subsequential compactness. Readability is standard Banach-space language. The target is exactly the disclosed bounded version and retains both equivalences.

## Mechanical checks and verdict

The read-only `python3 tools/mfg.py coherence` run for this audit emitted no warning for this statement and no argument-free `Prop` warning in its closure. The overall command exited 1 because the built book edition is out of date; its open-task warnings concern GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, not this theorem. The global upstream-declarations-without-notes count is informational. No build or audit-recording command was run, and this comparison does not claim a new kernel check. Source and challenge signatures were inspected directly.

Verdict: PASS

The note and formal target agree with the cited result in their explicitly stated setting; all hypotheses are accounted for above, and the stated restriction or generalization, where applicable, is justified under the project rules. No counterexample to the audited statement or mismatch was found.
