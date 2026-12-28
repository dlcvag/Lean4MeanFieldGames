# Fidelity comparison: Coercive-Of-Rpow-Lower-Bound-At-Point

## Premises reconstructed before opening implementation or challenge files

All requested notes declare `sources: []` and explicitly claim project-lemma or project-definition status under `plan.md` section 7. There is no printed-source theorem to reconstruct or citation in `literature/` to verify; that directory is absent in this checkout. These are independent mathematical expectations for the declared project result, not a claim to have read a printed source. The note read included its generated signature; the implementation and challenge files had not yet been opened when this premises section was written.

For any real normed X, subset K, dual-valued A, base point φ in K, c>0, ρ>1 and arbitrary real C1,C0, assume the stated power lower bound for all z in K. Conclude coercivity, with base point φ: the pairing divided by norm(v) tends to infinity as norm(v) tends to infinity in K. The error constants need not be nonnegative.

## Binder and definition-field inventory

Rows shared by several declarations apply separately to every occurrence. Nested quantifiers and the semantic fields of project bundles are included.

| Binder or hypothesis | Classification |
|---|---|
| X : Type* | typing |
| NormedAddCommGroup X | ruled (plan.md section 7, project lemmas and definitions) |
| NormedSpace ℝ X | ruled (plan.md section 7, project lemmas and definitions) |
| A : X → StrongDual ℝ X | ruled (plan.md section 7, project lemmas and definitions) |
| K : Set X | ruled (plan.md section 7, project lemmas and definitions) |
| φ : X | ruled (plan.md section 7, project lemmas and definitions) |
| hφ : φ ∈ K | ruled (plan.md section 7, project lemmas and definitions) |
| c : ℝ | ruled (plan.md section 7, project lemmas and definitions) |
| ρ : ℝ | ruled (plan.md section 7, project lemmas and definitions) |
| C1 : ℝ | ruled (plan.md section 7, project lemmas and definitions) |
| C0 : ℝ | ruled (plan.md section 7, project lemmas and definitions) |
| hc : 0 < c | ruled (plan.md section 7, project lemmas and definitions) |
| hρ : 1 < ρ | ruled (plan.md section 7, project lemmas and definitions) |
| hlb: power lower bound | ruled (plan.md section 7, project lemmas and definitions) |
| hlb: z : X | ruled (plan.md section 7, project lemmas and definitions) |
| hlb premise z ∈ K | ruled (plan.md section 7, project lemmas and definitions) |
| IsCoerciveOperator witness v0 : X | ruled (plan.md section 7, project lemmas and definitions) |
| IsCoerciveOperator witness membership v0 ∈ K | ruled (plan.md section 7, project lemmas and definitions) |
| IsCoerciveOperator: limit variable v along cobounded X ∩ K | ruled (plan.md section 7, project lemmas and definitions) |

## Comparison and independent proof

`lean/AnalysisBase/Monotone/StrictUniqueness.lean:153` and the challenge allow arbitrary real C1,C0, exactly as the prose. The note's generated Formal status signature still includes nonnegativity hypotheses from an earlier version; these are absent from the current public theorem. A private helper has them, but the public theorem invokes it with max(C1,0), max(C0,0). This stale generated display should be refreshed by the records tools, not mistaken for the current contract.

Unfolding `IsCoerciveOperator` at `lean/AnalysisBase/Spec/Monotone/Basic.lean:43` gives an existential base point in K and the limit of (Av−Av0)(v−v0)/norm(v) along the intersection of the cobounded filter with K. The prose's stronger identification v0=φ is justified by the inspected proof.

Independently, put t=norm(v−φ). Then t≥norm(v)−norm(φ), and t/norm(v) tends to 1 as norm(v) tends to infinity. The lower bound divided by t is c*t^(ρ−1)−C1−C0/t, which tends to infinity because c>0 and ρ>1. Multiply by t/norm(v), eventually positive and bounded below by 1/2, to obtain coercivity. Equivalently replace the errors by their nonnegative maxima and use eventual linear bounds. No sign condition on the original errors is needed.

The chosen base point is φ; the eventual radius may depend on the requested lower threshold, c,ρ,C1,C0 and norm(φ), never on the variable v. There is no claimed uniformity beyond this. On R with K=R, φ=0, A(x)(v)=xv, c=1, ρ=2, C1=C0=0 the premises hold and the quotient grows like abs(v). At v=0 division is Lean's totalized division, but the limit is eventually outside every positive-radius ball, so this junk value is irrelevant. A bounded nonempty K has the empty limiting filter and hence satisfies the definition automatically; the underlying definition documents this convention, and the theorem also has genuinely unbounded examples. The note does not assert existence from coercivity alone. There are no integral, derivative, support, dual-representation or weak-compactness traps.

## Mechanical checks and audit scope

`mfg.py coherence` was run without `--write`. The book fragment does not match this note. It reported stale ledger/book output elsewhere in this working tree and a global inventory of 476 upstream declarations without notes. It printed no argument-free Prop warning for this statement. The definitions inspected here have genuine parameters and no hidden assumed theorem. Those generated-output findings do not alter the current mathematical contract; no generated file was changed. This is a source-text fidelity audit, not a new build, kernel replay, or recorded approval. No other comparison was read.

Verdict: PASS — the current mathematical Statement agrees with the inspected declaration(s), with the qualifications above.
