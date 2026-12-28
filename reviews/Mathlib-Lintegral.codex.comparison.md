# Fidelity audit: Mathlib-Lintegral

## Source premises, recorded before reading the note

The front matter names upstream Mathlib and has `sources: []`. Thus the primary source is the pinned upstream definition and its documentation, not an uncited textbook. No literature citation is claimed or needs attribution to a passage in `literature/`. Since the subject is itself an upstream Lean definition, reading that source is necessary to reconstruct its contract; this is not a separate project implementation. No other system’s comparison was read.

Source: `.lake/packages/mathlib/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean:45–49`.

For every measurable space α, measure μ and arbitrary f : α → ℝ≥0∞, take the supremum of the integrals of all measurable simple functions g pointwise below f. The result may be infinite; measurability of f is not assumed.

## Binders and hypotheses

All type universes are typing parameters. Mathematical parameters below are arbitrary unless an internal conditional or existential is explicitly indicated.

| Binder or hypothesis | Classification |
| --- | --- |
| α : Type | source |
| m : MeasurableSpace α | source |
| μ : Measure α | source |
| f : α → ℝ≥0∞ | source |
| g : SimpleFunc α ℝ≥0∞ (supremum index) | source |
| ∀ x, g x ≤ f x (supremum restriction) | source |
| x : α (pointwise comparison) | source |
| v in the finite range of g (simple integral sum) | source |

## Comparison

Verdict: PASS

Source against note: the supremum over measurable finite-range functions is stated exactly; there is no added measurability hypothesis on f. Note against Lean: the two nested suprema at `Integral/Lebesgue/Basic.lean:49` are the supremum over g and proofs of g ≤ f. `MeasureTheory/Function/SimpleFunc.lean:959` defines the finite-range sum used in the note. The convention on extended multiplication, including zero times infinity, is expressly stated.

Definition body: PASS, the lower integral construction matches. Carrier/type: PASS, the output is ℝ≥0∞, not ℝ, and infinity is permitted in the input and output. Representative independence: PASS, the measure integral is invariant under changes on null sets; no selected representative is part of this definition. Characterization: PASS, measurable functions recover the nonnegative Lebesgue integral. The description using all measurable minorants is equivalent: each simple minorant is measurable, and all simple minorants of any measurable minorant are also below f. Arbitrary choice: PASS, a supremum is canonical; noncomputability does not select an arbitrary integral value.

Vacuity and junk: the zero simple function is always admissible. On a singleton of mass one, a constant c has lower integral c, including c=∞. A function infinite only on a null set contributes zero, as the note says. Unlike the Bochner integral, an infinite nonnegative integral is not replaced with zero. Restriction to a subset is explicitly a restricted measure. The default unmeasurable-function interpretation is the lower integral, not an assertion of measurability or integrability.

Readability and traps: all quantifiers and the extended-real conventions are exposed. No vector-valued integration claim, L∞ duality, compact-support statement, or weak compactness conclusion is present.

## Mechanical check and scope

The read-only `coherence.disguised_theorems` check used by `mfg.py coherence` was run on these ten notes and the existing production/challenge exports: no warnings. This declaration is present in the export and its recorded local closure is empty. The full coherence command was not used because it may rebuild stale exports and change files. There is no project-defined structure hiding an extra hypothesis here. These are upstream definition notes, not project theorem restatements: no challenge, weaker substitute theorem, or new proof is claimed. No audit record or git write was made.

Validation: `mfg.py audit-form` checks this comparison's verdict and binder table. Source paths are relative to the repository root.
