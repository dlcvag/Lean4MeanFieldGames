# Fidelity comparison: VI-Unique-Of-Strictly-Monotone

## Premises reconstructed before opening implementation or challenge files

All requested notes declare `sources: []` and explicitly claim project-lemma or project-definition status under `plan.md` section 7. There is no printed-source theorem to reconstruct or citation in `literature/` to verify; that directory is absent in this checkout. These are independent mathematical expectations for the declared project result, not a claim to have read a printed source. The note read included its generated signature; the implementation and challenge files had not yet been opened when this premises section was written.

For any real normed space X, subset K and map A into the dual, assume strict positivity of (Au-Av)(u-v) for all distinct u,v in K. Any two points of K satisfying the variational inequality against every point of K coincide. Convexity and closedness are unnecessary.

## Binder and definition-field inventory

Rows shared by several declarations apply separately to every occurrence. Nested quantifiers and the semantic fields of project bundles are included.

| Binder or hypothesis | Classification |
|---|---|
| X : Type* | typing |
| NormedAddCommGroup X | ruled (plan.md section 7, project lemmas and definitions) |
| NormedSpace ℝ X | ruled (plan.md section 7, project lemmas and definitions) |
| A : X → StrongDual ℝ X | ruled (plan.md section 7, project lemmas and definitions) |
| K : Set X | ruled (plan.md section 7, project lemmas and definitions) |
| hStrict: strict pairing positivity | ruled (plan.md section 7, project lemmas and definitions) |
| hStrict variable u : X | ruled (plan.md section 7, project lemmas and definitions) |
| hStrict premise u ∈ K | ruled (plan.md section 7, project lemmas and definitions) |
| hStrict variable v : X | ruled (plan.md section 7, project lemmas and definitions) |
| hStrict premise v ∈ K | ruled (plan.md section 7, project lemmas and definitions) |
| hStrict premise u ≠ v | ruled (plan.md section 7, project lemmas and definitions) |
| u1 : X | ruled (plan.md section 7, project lemmas and definitions) |
| u2 : X | ruled (plan.md section 7, project lemmas and definitions) |
| hu1 : u1 ∈ K | ruled (plan.md section 7, project lemmas and definitions) |
| hu2 : u2 ∈ K | ruled (plan.md section 7, project lemmas and definitions) |
| h1: ∀ v ∈ K, Au1(v−u1) ≥ 0 | ruled (plan.md section 7, project lemmas and definitions) |
| h2: ∀ v ∈ K, Au2(v−u2) ≥ 0 | ruled (plan.md section 7, project lemmas and definitions) |

## Comparison and independent proof

`lean/AnalysisBase/Monotone/StrictUniqueness.lean:49` and the challenge match the note, including strict rather than weak monotonicity, both solution memberships and both universally quantified VI hypotheses. No convexity, closure or existence of a solution is smuggled in.

Use v=u2 in the first VI and v=u1 in the second. Their sum gives (Au1−Au2)(u1−u2)≤0. If u1≠u2, hStrict gives strict positivity of exactly that pairing, a contradiction. This algebraic proof validates the normed-space generality and is stronger than an injectivity statement limited to zeros. The conclusion has no constants or choice witnesses.

Nonvacuity: on X=R, K=R, take A(x)(v)=xv and u1=u2=0. Strict monotonicity is the positivity of (u−v)^2. Empty K makes a conditional uniqueness theorem harmlessly vacuous but is not needed for the proof or example. No junk operators or integrals occur; the standard compact-support, L∞-duality, vector-completeness and L1-compactness traps are irrelevant.

## Mechanical checks and audit scope

`mfg.py coherence` was run without `--write`. The task `VI-STRICT-UNIQUENESS` is open although the note is marked proved. It reported stale ledger/book output elsewhere in this working tree and a global inventory of 476 upstream declarations without notes. It printed no argument-free Prop warning for this statement. The definitions inspected here have genuine parameters and no hidden assumed theorem. Those generated-output findings do not alter the current mathematical contract; no generated file was changed. This is a source-text fidelity audit, not a new build, kernel replay, or recorded approval. No other comparison was read.

Verdict: PASS — the current mathematical Statement agrees with the inspected declaration(s), with the qualifications above.
