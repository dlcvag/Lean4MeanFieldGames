# Fidelity comparison: Abs-Log-Sub-Le-Div-Min

## Premises recorded before opening Lean or the challenge

The note has `sources: []` and explicitly identifies a `project-lemma`. There is no printed theorem or bibliographic locator to reconstruct; `literature/` is absent in this checkout. The informal adaptation attribution is not a verifiable citation. Accordingly this audit uses the project-lemma ruling in plan.md section 7, not a claim of fidelity to an unidentified paper. I read the provenance and prose note to identify this scope, and recorded the following mathematical contract before opening either Lean statement.

Universally quantify positive real a and b. The anticipated bound is |log a-log b| ≤ |a-b|/min(a,b), with no other parameter or standing regularity assumption.

These are the project contract's premises, not premises purportedly extracted from a printed source. The independent justification below supplies the evidence required for a project lemma.

## Binder and hypothesis table

All mathematical premises below belong to the explicitly declared project lemma, rather than an unidentified printed source. Each `ruled` entry uses section 7; the independent proof follows. Implicit Lean arguments are universally quantified.

| Binder or hypothesis | Classification |
|---|---|
| a : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| b : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| ha : 0 < a | ruled (plan.md section 7, project-lemma ruling) |
| hb : 0 < b | ruled (plan.md section 7, project-lemma ruling) |

## Comparison and independent proof

Compared `vault/AnalysisBase/Convex/Abs-Log-Sub-Le-Div-Min.md`, `lean/AnalysisBase/Convex/LogInequalities.lean:111` and `Challenges/AnalysisBase/Convex/LogInequalities.lean:21`. The note and challenge state the same mathematical hypotheses and conclusion as the production declaration. No additional mathematical premise is hidden in an implicit argument. The source-to-note comparison is the explicitly disclosed project-lemma case: no printed result is claimed as covered.

Independent proof: assume a≥b by symmetry. For u∈[b,a], 1/u≤1/b, so integration gives log a−log b≤(a−b)/b. The logarithm is increasing, hence the absolute values and min reduce to this inequality. The case a=b gives equality. The multiplier is exactly 1; there is no existential constant depending secretly on a or b.

## Semantic checks

Positivity ensures the logarithms have their ordinary meaning and min(a,b)>0. No zero division, derivative fallback, or nonintegrable integral occurs in the target. The hypotheses are realized by a=b=1 and by distinct positive arguments. Standard real log, absolute value and min suffice; there is no project-defined bundle, representative or choice. The strict domain is appropriate for the real logarithm; a zero endpoint would not be an ordinary logarithmic inequality.


## Mechanical checks and scope

`mfg.py coherence` completed with exit status 1 (28 project problems). For this note it reports that task `LOG-SQRT-INEQUALITIES` points to an empty note field and names a different challenge. It also reports a stale `docs/ledger.csv`. It warns that this note is proved but its task remains claimed; that is workflow state, not an extra hypothesis. No zero-argument `Prop` warning was emitted for this statement. The overall warning about 369 upstream declarations without notes is a documentation backlog, not evidence of a hidden assumption in these signatures. I inspected the relevant definitions and explicit assumptions; no fixed unproved proposition is assumed. I did not change records or run a build, audit, approval, or review-recording command.

The known traps concerning compact support inside domains, L-infinity duality, and L1 weak compactness are absent. Vector-valued quantities, where present, are explicitly finite real vectors with the norm identified above; no unexpressed target-space regularity is needed. These are readable elementary estimates with an identified use in the note, not substitutes for an advertised PDE theorem. No other auditor's comparison was read.

Verdict: PASS — the stated project lemma is mathematically faithful to its prose contract, with the integration issues and provenance limit recorded above.

Form validation: `mfg.py audit-form` is run on this comparison with the other eleven requested comparisons.
