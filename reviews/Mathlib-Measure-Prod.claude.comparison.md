# Audit of Mathlib-Measure-Prod (claude)

Fingerprint audited: `f561c8a99ecaf36b822e2fb45a4eb63652ab677c4b34125db5422283e9b268b4`

## Premises from the source
The source is Mathlib itself (`upstream: "Mathlib"`, no literature source). Reconstructed before reading the note's Statement: Mathlib.MeasureTheory.Measure.Prod: `protected irreducible_def prod (μ) (ν) : Measure (α × β) := if SFinite ν then bind μ (fun x => map (Prod.mk x) ν) else 0`; docstring: junk value 0 when ν is not s-finite. Proved: `prod_apply` gives `μ.prod ν s = ∫⁻ x, ν (Prod.mk x ⁻¹' s) ∂μ` for measurable s when `SFinite ν`.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| α, β with MeasurableSpace | source | factors |
| μ : Measure α | source | first factor, arbitrary |
| ν : Measure β | source | second factor, s-finite for the nonzero branch |
| SFinite ν (the test inside the `if`) | typing | Mathlib's condition for the product to be the intended one; the note states it and the 0 fallback |

No structure or bundle of the project is used; the definition is Mathlib's own.

## Definition verdicts
Body: matches, including the formula on measurable sets and the zero junk value for non-s-finite ν (the note says even a finite μ gives 0). Carrier: Measure (α × β). Representatives: n/a. Characterizes the source: for σ-finite factors it is the unique measure with rectangle values μ(A)ν(B), as the second Behaviour bullet says, and the Fidelity section explains that the textbook σ-finite case is the relevant one. Choice/junk: the fallback is explicit and stated.

## Source against note
`s-finite = countable sum of finite measures` is the right definition. Links (Minkowski-Integral-Inequality and the three AestronglyMeasurable notes) exist.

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
