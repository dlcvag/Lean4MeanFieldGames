# Fidelity audit: Mathlib-Measure-Prod

## Source premises, recorded before reading the note

The front matter names upstream Mathlib and has `sources: []`. Thus the primary source is the pinned upstream definition and its documentation, not an uncited textbook. No literature citation is claimed or needs attribution to a passage in `literature/`. Since the subject is itself an upstream Lean definition, reading that source is necessary to reconstruct its contract; this is not a separate project implementation. No other system’s comparison was read.

Source: `.lake/packages/mathlib/Mathlib/MeasureTheory/Measure/Prod.lean:169–176`.

For any two measurable spaces and measures μ, ν, the product is defined by integration of the kernel x ↦ map (x,·) ν when ν is s-finite, and by zero otherwise. No s-finiteness instance is a binder of the definition. Rectangle identities must retain their hypotheses.

## Binders and hypotheses

All type universes are typing parameters. Mathematical parameters below are arbitrary unless an internal conditional or existential is explicitly indicated.

| Binder or hypothesis | Classification |
| --- | --- |
| α : Type | source |
| β : Type | source |
| MeasurableSpace α | source |
| MeasurableSpace β | source |
| μ : Measure α | source |
| ν : Measure β | source |
| SFinite ν (internal good-branch test) | source |
| E : Set (α × β) (section formula) | source |
| MeasurableSet E (section formula premise) | source |
| x : α (integral variable) | source |
| y : β (section variable) | source |
| SigmaFinite μ (rectangle uniqueness claim) | source |
| SigmaFinite ν (rectangle uniqueness claim) | source |
| A : Set α (rectangle claim) | source |
| B : Set β (rectangle claim) | source |
| MeasurableSet A (rectangle claim) | source |
| MeasurableSet B (rectangle claim) | source |

## Comparison

Verdict: PASS

Source against note: the asymmetric s-finiteness condition is explicit and the zero fallback is repeated in Behaviour and Fidelity. Note against Lean: `Measure/Prod.lean:172–173` tests only the second factor. `prod_apply` at lines 224–229 proves the section formula with SFinite ν, allowing arbitrary μ. The stronger two-sided sigma-finiteness assumptions in the separate uniqueness claim are appropriate; the note does not assert uniqueness for all measures.

Definition body: PASS, the kernel/bind construction and section formula agree. Carrier/type: PASS, the product measurable space and a measure on α×β. Representative independence: PASS, sections and integration define the measure independently of choices of representatives. Characterization: PASS, the note specifies the conventional s-finite product and separately defines the exceptional case; it does not apply the usual rectangle characterization to that exceptional case. Arbitrary choice: PASS, no arbitrary witness affects the result; zero outside SFinite ν is an explicit convention.

Vacuity and junk: two one-point probability measures have product mass one. For an uncountable discrete space with counting measure as ν, ν is not s-finite: every finite measure has at most countably many atoms of positive mass, so a countable sum cannot give mass one to every singleton. Even with μ a one-point probability measure, the defined product is then zero. This is exactly the note's warning, not an omitted hypothesis. The mathematical uniqueness assertion for sigma-finite factors follows by covering with finite rectangles and measure uniqueness on their generating rectangle systems.

Readability and traps: s-finite is defined and distinguished from sigma-finite. There is no hidden finiteness assumption on μ in the primary formula, no Bochner-integral zero mistaken for an analytic value, and no unsupported Fubini, duality, or compactness conclusion.

## Mechanical check and scope

The read-only `coherence.disguised_theorems` check used by `mfg.py coherence` was run on these ten notes and the existing production/challenge exports: no warnings. This declaration is present in the export and its recorded local closure is empty. The full coherence command was not used because it may rebuild stale exports and change files. There is no project-defined structure hiding an extra hypothesis here. These are upstream definition notes, not project theorem restatements: no challenge, weaker substitute theorem, or new proof is claimed. No audit record or git write was made.

Validation: `mfg.py audit-form` checks this comparison's verdict and binder table. Source paths are relative to the repository root.
