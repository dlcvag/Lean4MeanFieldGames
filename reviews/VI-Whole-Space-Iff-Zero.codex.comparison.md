# Fidelity comparison: VI-Whole-Space-Iff-Zero

## Premises reconstructed before opening implementation or challenge files

All requested notes declare `sources: []` and explicitly claim project-lemma or project-definition status under `plan.md` section 7. There is no printed-source theorem to reconstruct or citation in `literature/` to verify; that directory is absent in this checkout. These are independent mathematical expectations for the declared project result, not a claim to have read a printed source. The note read included its generated signature; the implementation and challenge files had not yet been opened when this premises section was written.

For every real normed space X, every map A into its continuous dual and every u, positivity of A(u)(v-u) for all v in X is equivalent to A(u)=0. No continuity or monotonicity of A is required.

## Binder and definition-field inventory

Rows shared by several declarations apply separately to every occurrence. Nested quantifiers and the semantic fields of project bundles are included.

| Binder or hypothesis | Classification |
|---|---|
| X : Type* | typing |
| NormedAddCommGroup X | ruled (plan.md section 7, project lemmas and definitions) |
| NormedSpace ℝ X | ruled (plan.md section 7, project lemmas and definitions) |
| A : X → StrongDual ℝ X | ruled (plan.md section 7, project lemmas and definitions) |
| u : X | ruled (plan.md section 7, project lemmas and definitions) |
| VI test v : X (all of X, not just a subset) | ruled (plan.md section 7, project lemmas and definitions) |

## Comparison and independent proof

`lean/AnalysisBase/Monotone/StrictUniqueness.lean:35` and the corresponding challenge agree exactly with the note. StrongDual is the continuous real dual; the topology on that dual is unused. It is not a project bundle hiding an assumption about A.

Test v=u+w and v=u−w for an arbitrary w. Linearity of Au gives Au(w)≥0 and −Au(w)≥0, hence Au(w)=0. Extensionality of linear maps gives Au=0. Conversely the zero functional satisfies every inequality. This proof works in the stated normed-space generality of `plan.md` section 14 and needs no completeness, continuity of A, reflexivity or monotonicity.

There are no output constants or chosen witnesses. A=0 supplies a nonvacuous example at every u. No quotient representative, integral, derivative, division, compact-support condition, L∞ dual representation or weak convergence is involved. The equivalence is the full advertised project lemma, with the universal test domain crucial to its meaning.

## Mechanical checks and audit scope

`mfg.py coherence` was run without `--write`. No statement-specific warning was printed. It reported stale ledger/book output elsewhere in this working tree and a global inventory of 476 upstream declarations without notes. It printed no argument-free Prop warning for this statement. The definitions inspected here have genuine parameters and no hidden assumed theorem. Those generated-output findings do not alter the current mathematical contract; no generated file was changed. This is a source-text fidelity audit, not a new build, kernel replay, or recorded approval. No other comparison was read.

Verdict: PASS — the current mathematical Statement agrees with the inspected declaration(s), with the qualifications above.
