# Fidelity comparison: Riesz-Compact-Ball-Theorem

Auditor: codex. Date: 2026-11-23.

## Source reconstruction, recorded before note and Lean inspection

Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations (2011), Theorem 6.5, printed p.160: for every normed vector space E, compactness of its closed unit ball B_E implies that E is finite dimensional. Although §6.1 has a standing Banach-space convention, this theorem explicitly says n.v.s.; completeness is not an assumption. The scalar convention is real; §11.4, p.366 says §§6.1–6.2 are unchanged over C. B_E means {x : ‖x‖ ≤ 1}, compact in the norm topology, not weakly compact. The reverse implication is the finite-dimensional Heine–Borel fact. There are no chosen constants or witnesses in the implication. Positive radii and arbitrary centers, if used, require a translation/scaling equivalence with B_E; radius zero cannot characterize finite dimension.

Source checked directly in `literature/books/foundations/Brezis2011.pdf`; bibliography key `brezisFunctionalAnalysisSobolev2010` resolves to the 2011 book. Only citation metadata was inspected before this reconstruction; no note body, project Lean, challenge, or other comparison was read.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| Universe `u_1` | typing | Size parameter only. |
| `E : Type u_1` | source | Arbitrary normed vector space of Theorem 6.5. |
| `[NormedAddCommGroup E]` | source | Normed additive structure in “n.v.s.”; not a seminormed quotient. |
| `[NormedSpace ℝ E]` | standing | The real scalar convention of Chapters 1–6. |

No project-defined structure or bundle occurs in the statement, so there are no hidden project fields to classify. There are no additional theorem hypotheses or existential binders.

## Comparison and independent checks

Source against note: the note correctly identifies Theorem 6.5, p.160, and explicitly distinguishes the printed forward implication from the standard reverse implication added to form an equivalence. Completeness is not silently dropped: this particular source theorem expressly uses a normed vector space rather than a Banach space. The converse follows because a finite-dimensional real normed space is linearly homeomorphic to ℝⁿ and its closed unit ball is closed and bounded. The chapter's explicitly weaker n.v.s. premise controls over its general Banach-space convention.

Note against Lean: `lean/AnalysisBase/FunctionalAnalysis/CompactOperatorBasics.lean:66` and the target in `Challenges/AnalysisBase/FunctionalAnalysis/CompactOperatorBasics.lean:33` have the same signature. `Metric.closedBall (0 : E) 1` is exactly `{x | ‖x‖ ≤ 1}` in the norm topology. `FiniteDimensional ℝ E` asserts actual finite dimension; it is not an equality involving `finrank` that could become zero in infinite dimension. Both directions of the equivalence are present.

The named Mathlib restatement was checked: the forward proof directly invokes `FiniteDimensional.of_isCompact_closedBall₀ ℝ one_pos h`, whose source is `.lake/packages/mathlib/Mathlib/Analysis/Normed/Module/FiniteDimension.lean:468`. Its positive-radius premise is discharged by the fixed radius one. The reverse proof invokes compactness of closed balls in a finite-dimensional real normed space. Thus the equivalence is a thin local corollary of the named upstream result plus the standard converse, as the note says.

Independent proof check: if E is infinite dimensional, repeatedly apply Riesz's lemma to the finite-dimensional span of earlier vectors to get unit vectors with mutual distances at least 1/2. This contradicts total boundedness of a compact unit ball. The converse is Heine–Borel as above. Neither argument needs completeness as an extra premise.

Vacuity and boundaries: E=ℝ satisfies the hypotheses and both sides; the zero space also has a compact unit ball and finite dimension. For infinite-dimensional ℓ², the unit basis prevents compactness, so the theorem is not accidentally asserting compactness of every bounded set. Radius one excludes the misleading radius-zero ball. No derivative, integral, quotient representative, arbitrary choice, or division occurs in the statement. The conclusion has no selected constant or witness; its dimension is that of E alone. The target is the full Riesz criterion with its converse and is readable in ordinary functional-analysis language. The compact-support, L∞-duality, vector-valued integration and L¹ weak-subsequence traps are not invoked.

Verdict: PASS

The source's premises and the note's equivalence match the challenge and implementation; the added converse is standard and expressly disclosed.

## Mechanical warnings and scope

The root auditor ran `python3 tools/mfg.py coherence` without `--write`. There was no warning for this statement and no zero-argument `Prop` warning in its closure. The command's failure was the unrelated built-book edition being out of date; its task warnings concerned GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, and it reported an aggregate 331 upstream declarations without notes. None supplies or hides a premise here. This is a source/statement audit, not a fresh compilation or kernel replay. No other comparison was read; no audit was recorded.
