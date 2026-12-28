# Audit of Mathlib-Measure-Comap (claude)

Fingerprint audited: `e6bf4c8b09ef0c59eb5111e67cce3ab2c9034cfb6e7b8c40d6b8dd44aa87ad1b`

## Premises from the source
The source is Mathlib itself (`upstream: "Mathlib"`, no literature source). Reconstructed before reading the note's Statement: Mathlib.MeasureTheory.Measure.Comap: `def comap (f : α → β) (μ : Measure β) : Measure α := if hf : Injective f ∧ ∀ s, MeasurableSet s → NullMeasurableSet (f '' s) μ then (OuterMeasure.comap f μ.toOuterMeasure).toMeasure _ else 0`; docstring: on measurable s, `comap f μ s = μ (f '' s)`.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| α, β with MeasurableSpace | source | source and target spaces |
| f : α → β | source | map |
| μ : Measure β | source | measure to pull back |
| Injective f and images of measurable sets null-measurable (the test inside the `if`) | source | the note states both conditions and the 0 fallback |

No structure or bundle of the project is used; the definition is Mathlib's own.

## Definition verdicts
Body: matches (induced by the pullback outer measure, zero measure otherwise). Carrier: Measure α. Representatives: n/a. Characterizes the source: gives μ(f '' s) on measurable s when the condition holds; the note says so. Junk value: the zero measure when the hypotheses fail, stated in Statement and Behaviour. The remark that for `Subtype.val : s → β` with s measurable or null-measurable it is the subspace measure is right: val is injective, and the image of a measurable subset of s is u ∩ s with u measurable, which is null-measurable.

## Source against note
Fidelity correctly contrasts `μ.restrict s` with `comap Subtype.val μ`. Link Kolmogorov-Riesz exists.

## Note against Lean
The lean field names the Mathlib declaration and the generated block shows its signature, which agrees with the Statement.

## Vacuity and junk values
No hypotheses that could be unsatisfiable; every junk value of the definition is stated in the note (see above), so the Statement is not true only by an unstated Lean convention.

## Readability
Plain mathematics; the note's generality is Mathlib's own.

## Weak target
Not applicable: it restates a Mathlib definition.

## Mechanical warnings
No `Prop` with no arguments in the closure; nothing to address.

Verdict: PASS
