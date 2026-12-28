# Fidelity audit: Mathlib-Mem-Lp

## Source premises, recorded before reading the note

The front matter names upstream Mathlib and has `sources: []`. Thus the primary source is the pinned upstream definition and its documentation, not an uncited textbook. No literature citation is claimed or needs attribution to a passage in `literature/`. Since the subject is itself an upstream Lean definition, reading that source is necessary to reconstruct its contract; this is not a separate project implementation. No other system’s comparison was read.

Source: `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean:89–156`.

For every measurable α, target ε with an extended norm and topology, function f, exponent p in ℝ≥0∞ and measure μ, membership means eLpNorm f p μ < ∞. The norm is ∞ when f is not a.e. strongly measurable; otherwise it is zero at p=0, an integral power at 0<p<∞, and an essential supremum at p=∞.

## Binders and hypotheses

All type universes are typing parameters. Mathematical parameters below are arbitrary unless an internal conditional or existential is explicitly indicated.

| Binder or hypothesis | Classification |
| --- | --- |
| α : Type | source |
| ε : Type | source |
| m0 : MeasurableSpace α | source |
| ENorm ε | source |
| TopologicalSpace ε | source |
| f : α → ε | source |
| p : ℝ≥0∞ | source |
| μ : Measure α (optional syntactic default) | source |
| AEStronglyMeasurable f μ (norm branch, entailed by membership) | source |
| 0 < p (finite positive exponent characterization) | source |
| p < ∞ (finite positive exponent characterization) | source |
| p = ∞ (essential-supremum characterization) | source |
| p = 0 (Behaviour endpoint) | source |
| p = 1 (Integrable equivalence) | source |

## Comparison

Verdict: PASS

Source against note: the note tracks the current upstream definition, not an older presentation of MemLp as an explicit conjunction. Note against Lean: `LpSeminorm/Defs.lean:154–155` is precisely eLpNorm < ∞; lines 93–98 put the measurability test before the p=0 branch. Thus the claimed equivalence with a.e. strong measurability and finite power integral for positive finite p is correct. Raising a nonnegative extended number to a positive finite power preserves whether it is infinite. The p=1 claim is `memLp_one_iff_integrable` in `Function/L1Space/Integrable.lean:65`.

Definition body: PASS. Carrier/type: PASS, this is a predicate on functions, not the quotient Lp type; ENorm and a topology suffice, with no completeness or vector structure demanded. Representative independence: PASS, the predicate and norm are invariant under μ-a.e. equality. Characterization: PASS, including both special endpoints; p=0 is not claimed to be an ordinary normed Lp space. Arbitrary choice: PASS, branch tests are classical but the truth value is fixed. The default μ argument is notation convenience, not a restriction on measures.

Vacuity and junk: real zero functions satisfy the predicate for every p and μ. Real constant one on counting measure on the naturals fails for positive finite p, but belongs at p=∞ and p=0. A function that is not a.e. strongly measurable fails even at p=0. This checks the important order of the branches. No unconditional use of 1/p at p=0 or of p.toReal at p=∞ occurs in the note.

Readability and traps: the description of a standard vector space in Fidelity applies to ordinary normed vector targets E; the primary Statement correctly allows the upstream ENorm/topological target and claims only a predicate there. Neither completeness nor scalar duality is inferred from membership. No L1-boundedness compactness or compact-support claim is present.

## Mechanical check and scope

The read-only `coherence.disguised_theorems` check used by `mfg.py coherence` was run on these ten notes and the existing production/challenge exports: no warnings. This declaration is present in the export and its recorded local closure is empty. The full coherence command was not used because it may rebuild stale exports and change files. There is no project-defined structure hiding an extra hypothesis here. These are upstream definition notes, not project theorem restatements: no challenge, weaker substitute theorem, or new proof is claimed. No audit record or git write was made.

Validation: `mfg.py audit-form` checks this comparison's verdict and binder table. Source paths are relative to the repository root.
