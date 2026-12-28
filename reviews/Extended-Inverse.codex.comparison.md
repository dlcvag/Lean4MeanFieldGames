# Fidelity comparison: Extended-Inverse

## Premises reconstructed before opening implementation or challenge files

All requested notes declare `sources: []` and explicitly claim project-lemma or project-definition status under `plan.md` section 7. There is no printed-source theorem to reconstruct or citation in `literature/` to verify; that directory is absent in this checkout. These are independent mathematical expectations for the declared project result, not a claim to have read a printed source. The note read included its generated signature; the implementation and challenge files had not yet been opened when this premises section was written.

For arbitrary real functions g and h, require h(z) ≥ 0 for every real z, g(h(z)) = z for z ≥ g(0), and h(z) = 0 for z < g(0). A separate total choice function selects a nonnegative preimage if one exists, otherwise zero. It is an actual extended inverse only under suitable existence and monotonicity hypotheses.

## Binder and definition-field inventory

Rows shared by several declarations apply separately to every occurrence. Nested quantifiers and the semantic fields of project bundles are included.

| Binder or hypothesis | Classification |
|---|---|
| g : ℝ → ℝ | ruled (plan.md section 7, project lemmas and definitions) |
| gInv : ℝ → ℝ (predicate only) | ruled (plan.md section 7, project lemmas and definitions) |
| z : ℝ (choice function argument) | ruled (plan.md section 7, project lemmas and definitions) |
| Predicate nonnegativity: ∀ z : ℝ | ruled (plan.md section 7, project lemmas and definitions) |
| Predicate inversion: ∀ z : ℝ | ruled (plan.md section 7, project lemmas and definitions) |
| Predicate inversion premise: g(0) ≤ z | ruled (plan.md section 7, project lemmas and definitions) |
| Predicate zero clause: ∀ z : ℝ | ruled (plan.md section 7, project lemmas and definitions) |
| Predicate zero premise: z < g(0) | ruled (plan.md section 7, project lemmas and definitions) |
| Choice witness m : ℝ | ruled (plan.md section 7, project lemmas and definitions) |
| Choice witness condition: 0 ≤ m | ruled (plan.md section 7, project lemmas and definitions) |
| Choice witness condition: g(m)=z | ruled (plan.md section 7, project lemmas and definitions) |

## Comparison and independent justification

Inspected `lean/MFG/Spec/Systems/ExtendedInverse.lean:31` and `:38`. There is no challenge, as declared. The three conjuncts are exactly the note's definition. The second declaration is a total selection function, not an unconditional existence theorem for the predicate. The note explicitly distinguishes these.

Body: PASS. The predicate requires all three defining conditions; the selection tests exactly the existence of a nonnegative preimage.

Carrier/type: PASS. A real-valued function with an explicit nonnegativity clause correctly represents a map into the nonnegative half-line. Negative input values of g are irrelevant. For the selection, every selected preimage is nonnegative, and the fallback is zero.

Representative independence: PASS. Inputs are actual functions, not quotient representatives; extensionally equal functions have the same selection. No a.e. inverse is claimed.

Characterization: PASS. Under continuity, strict monotonicity and unboundedness, IVT supplies a unique nonnegative preimage above g(0), and strict monotonicity excludes preimages below g(0). At g(0) the unique preimage is 0. Thus the choice satisfies the predicate in precisely the advertised regime.

Arbitrary choice: PASS with an explicit domain-of-validity qualification. `Classical.choose` is real and acknowledged, not disguised as a canonical inverse for arbitrary g. For g=0 and z=1 the fallback is 0 and does not invert g; the note explicitly warns of this. For noninjective g there may be multiple admissible preimages. Under strict monotonicity there is only one and choice becomes mathematically immaterial.

The witness g(m)=m gives the nonvacuous function max(z,0). No integral, derivative, or division is involved. The definition is readable and is the actual elimination object for the companion complementarity result, not a weakened theorem. Compact-support, L∞ duality, vector completeness and L1 compactness traps do not arise.

## Mechanical checks and audit scope

`mfg.py coherence` was run without `--write`. No statement-specific warning was printed. It reported stale ledger/book output elsewhere in this working tree and a global inventory of 476 upstream declarations without notes. It printed no argument-free Prop warning for this statement. The definitions inspected here have genuine parameters and no hidden assumed theorem. Those generated-output findings do not alter the current mathematical contract; no generated file was changed. This is a source-text fidelity audit, not a new build, kernel replay, or recorded approval. No other comparison was read.

Verdict: PASS — the current mathematical Statement agrees with the inspected declaration(s), with the qualifications above.
