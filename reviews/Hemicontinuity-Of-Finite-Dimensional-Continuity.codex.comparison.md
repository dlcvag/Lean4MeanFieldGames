# Fidelity comparison: Hemicontinuity-Of-Finite-Dimensional-Continuity

## Premises reconstructed before opening implementation or challenge files

All requested notes declare `sources: []` and explicitly claim project-lemma or project-definition status under `plan.md` section 7. There is no printed-source theorem to reconstruct or citation in `literature/` to verify; that directory is absent in this checkout. These are independent mathematical expectations for the declared project result, not a claim to have read a printed source. The note read included its generated signature; the implementation and challenge files had not yet been opened when this premises section was written.

For every real normed space X, convex subset K, and map A into the dual, assume each scalar pairing with an arbitrary fixed φ in X is continuous on K intersected with each finite-dimensional linear subspace M. Conclude continuity along every segment between points of K, including its endpoints, tested against every φ.

## Binder and definition-field inventory

Rows shared by several declarations apply separately to every occurrence. Nested quantifiers and the semantic fields of project bundles are included.

| Binder or hypothesis | Classification |
|---|---|
| X : Type* | typing |
| NormedAddCommGroup X | ruled (plan.md section 7, project lemmas and definitions) |
| NormedSpace ℝ X | ruled (plan.md section 7, project lemmas and definitions) |
| A : X → StrongDual ℝ X | ruled (plan.md section 7, project lemmas and definitions) |
| K : Set X | ruled (plan.md section 7, project lemmas and definitions) |
| hK_conv: Convex ℝ K | ruled (plan.md section 7, project lemmas and definitions) |
| hFin: continuity of every scalar pairing on K ∩ M | ruled (plan.md section 7, project lemmas and definitions) |
| hFin: M : Submodule ℝ X | ruled (plan.md section 7, project lemmas and definitions) |
| hFin: FiniteDimensional ℝ M | ruled (plan.md section 7, project lemmas and definitions) |
| hFin: φ : X | ruled (plan.md section 7, project lemmas and definitions) |
| Pairing argument u : X restricted to K ∩ M | ruled (plan.md section 7, project lemmas and definitions) |
| IsHemicontinuousOperator: u : X | ruled (plan.md section 7, project lemmas and definitions) |
| IsHemicontinuousOperator: u ∈ K | ruled (plan.md section 7, project lemmas and definitions) |
| IsHemicontinuousOperator: v : X | ruled (plan.md section 7, project lemmas and definitions) |
| IsHemicontinuousOperator: v ∈ K | ruled (plan.md section 7, project lemmas and definitions) |
| IsHemicontinuousOperator: w : X | ruled (plan.md section 7, project lemmas and definitions) |
| IsHemicontinuousOperator: t : ℝ on [0,1] | ruled (plan.md section 7, project lemmas and definitions) |

## Comparison and independent proof

`lean/AnalysisBase/Monotone/StrictUniqueness.lean:67` and its challenge match the prose. `lean/AnalysisBase/Spec/Monotone/Basic.lean:52` defines hemicontinuity as continuity of every scalar pairing along the entire closed segment. It neither assumes the conclusion nor adds an argument-free proposition. The scalar test φ ranges over X, not merely M; finite dimensionality is imposed on the tested subspace, not X.

For fixed u,v in K and w in X, let M=span{u,v}. It is finite dimensional, the map γ(t)=(1−t)u+tv is continuous, and for t∈[0,1] it belongs to both M and K by linearity and convexity. Compose the continuity furnished by hFin for M,w with γ. This proves the required closed-interval continuity, endpoints included, in any real normed space. It verifies the permitted functional-analysis generality directly.

There are no conclusion constants; the proof's auxiliary M depends only on u,v. A=0 and K=X give a nonvacuous example. The project predicate is exactly the scalar-segment convention in the note, not norm continuity into the dual. No integrals, derivatives, divisions, compact-support, dual-representation, or compactness claims occur; this is the advertised bridge lemma.

## Mechanical checks and audit scope

`mfg.py coherence` was run without `--write`. No statement-specific warning was printed. It reported stale ledger/book output elsewhere in this working tree and a global inventory of 476 upstream declarations without notes. It printed no argument-free Prop warning for this statement. The definitions inspected here have genuine parameters and no hidden assumed theorem. Those generated-output findings do not alter the current mathematical contract; no generated file was changed. This is a source-text fidelity audit, not a new build, kernel replay, or recorded approval. No other comparison was read.

Verdict: PASS — the current mathematical Statement agrees with the inspected declaration(s), with the qualifications above.
