# Fidelity audit: Mathlib-Measure-Comap

## Source premises, recorded before reading the note

The front matter names upstream Mathlib and has `sources: []`. Thus the primary source is the pinned upstream definition and its documentation, not an uncited textbook. No literature citation is claimed or needs attribution to a passage in `literature/`. Since the subject is itself an upstream Lean definition, reading that source is necessary to reconstruct its contract; this is not a separate project implementation. No other system’s comparison was read.

Source: `.lake/packages/mathlib/Mathlib/MeasureTheory/Measure/Comap.lean:45–70`.

For measurable spaces α and β, arbitrary f : α → β and measure μ on β, define the pullback. The image formula requires injectivity and null-measurability of every image of a measurable set. Outside this branch the value is zero. The good branch extends the image prescription to a measure.

## Binders and hypotheses

All type universes are typing parameters. Mathematical parameters below are arbitrary unless an internal conditional or existential is explicitly indicated.

| Binder or hypothesis | Classification |
| --- | --- |
| α : Type | source |
| β : Type | source |
| MeasurableSpace α | source |
| MeasurableSpace β | source |
| f : α → β | source |
| μ : Measure β | source |
| Injective f (good-branch condition) | source |
| s : Set α (every set in the branch test) | source |
| MeasurableSet s (premise in the branch test) | source |
| NullMeasurableSet (f image s) μ (required image property) | source |
| s : Set α (application formula) | source |
| NullMeasurableSet s (comap f μ), or MeasurableSet s (formula premise) | source |

## Comparison

Verdict: PASS

Source against note: the note supplies injectivity, which must not be omitted even though the short upstream docstring emphasizes image measurability. It also distinguishes null-measurable images from measurable images. Note against Lean: the conjunction at `Measure/Comap.lean:65`, the outer-measure extension, and the zero branch agree exactly. The extra null-measurable-set formula is justified by `comap_apply₀` at lines 75–79.

Definition body: PASS. Carrier/type: PASS, a measure on α, whereas μ is on β. Representative independence: PASS, the construction extends the fixed pullback outer measure and uses no chosen pointwise function representative. It is not claimed to be invariant under arbitrary a.e. modification of f: injectivity is a global property. Characterization: PASS, the good branch has the stated image formula; the note does not characterize the bad branch by that formula. Arbitrary choice: PASS, the conditional zero value is explicit and the measure extension is canonical.

Vacuity and junk: identity maps meet the conditions, giving back μ. A constant map from two points to a one-point probability space is not injective and produces the zero measure, not the image-mass assignment; the note handles precisely this trap. For inclusion of a null-measurable subset, each subtype-measurable set has image equal to the intersection of that subset with an ambient measurable set, hence is null-measurable. This verifies the advertised subtype case. The induced measure lives on the subtype; restriction stays on the ambient space.

Readability and traps: all conditions have their ordinary measure-theoretic interpretation. Nothing asserts that compact support relative to a restricted measure gives support inside an open set. No vector integration, weak compactness, or duality theorem is asserted.

## Mechanical check and scope

The read-only `coherence.disguised_theorems` check used by `mfg.py coherence` was run on these ten notes and the existing production/challenge exports: no warnings. This declaration is present in the export and its recorded local closure is empty. The full coherence command was not used because it may rebuild stale exports and change files. There is no project-defined structure hiding an extra hypothesis here. These are upstream definition notes, not project theorem restatements: no challenge, weaker substitute theorem, or new proof is claimed. No audit record or git write was made.

Validation: `mfg.py audit-form` checks this comparison's verdict and binder table. Source paths are relative to the repository root.
