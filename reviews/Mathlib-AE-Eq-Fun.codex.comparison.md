# Fidelity audit: Mathlib-AE-Eq-Fun

## Source premises (recorded before reading the note body or Lean declarations)

The note metadata identifies upstream Mathlib and has `sources: []`. There is no paper citation to verify in `literature/`. The source is the pinned upstream documentation in `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/AEEqFun.lean`, read separately from its declarations.

For every measurable domain α, topological codomain β and measure μ on α, form the equivalence classes of almost everywhere strongly measurable functions α → β under μ-almost-everywhere equality. No integrability, finite measure, or norm is required.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| α : Type | typing |
| β : Type | typing |
| MeasurableSpace α | source |
| TopologicalSpace β | source |
| μ : Measure α | source |
| underlying f : α → β | source |
| AEStronglyMeasurable f μ (subtype condition) | source |
| underlying g : α → β in the equivalence relation | source |
| AEStronglyMeasurable g μ (subtype condition) | source |

## Comparison and definition checks

Verdict: PASS

Source against note: the quotient, its measurability condition, and its a.e. relation agree. No integrability or codomain Borel structure is inserted. The textbook sentence is contextual, not a citation to a specific external result.

Note against Lean: `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/AEEqFun.lean:96` defines `Measure.aeEqSetoid` on the stated subtype by eventual equality for the a.e. filter; line 106 defines `AEEqFun` as its quotient. A.e. equality is equivalent to the disagreement set having measure zero, without requiring that set itself to be measurable. `mk_eq_mk` at line 170 checks the quotient characterization.

Definition body: PASS. Carrier/type: PASS; the quotient universe is the maximum of the two carrier universes. Representative independence: PASS, by the equivalence relation and `Quotient.eq''`; reflexivity, symmetry and transitivity are supplied explicitly. Characterization: PASS, exactly the asserted classes, not just a map into a larger space. Arbitrary choice: PASS, no chosen representative enters the quotient definition; the separate coercion does use choice.

Vacuity and boundary cases: on a one-point domain with real target, constants give actual elements. At μ=0 every existing function class agrees with every other; the note correctly allows an empty carrier when α is nonempty and β empty. Empty α causes no contradiction. Its algebraic lifting claim includes the necessary continuity of the operations. No default integral, derivative, or division occurs. This is a definition, not a weakened target theorem. Its general topological setting is precisely the upstream construction used for Lp, and is readable as a quotient of strongly measurable functions.

## Mechanical checks and scope

All binders above are those of the pinned upstream declaration, with internal quantifiers listed where needed. Universe levels are typing parameters. No project-defined structure or bundle occurs, so there are no hidden project fields to classify; upstream Lp, continuous-linear-map, topology and measure bundles have their usual meanings described above. Default measure arguments are elaboration defaults, not extra hypotheses.

For mechanical warnings I ran the exact read-only `coherence.disguised_theorems` checker used by `mfg.py coherence`, restricted to these ten notes and the existing production export, without invoking its rebuild/record-loading wrapper. Each of the ten declarations is present and has an empty project-local closure; the checker returned no warnings. No argument-free project Prop is hidden in these definitions. I did not run a rebuild or read another auditor's comparison. These are upstream definitions with no challenge, not theorem proofs awaiting kernel validation.

The remaining known traps (compact support versus support inside an open domain, identification of the full L∞ dual, and weak subsequences from mere L1 boundedness) are not asserted here. Where relevant, vector-valued and representative issues are addressed explicitly above. No source misprint is being silently repaired, and no external paper correspondence is claimed.

Validation: `mfg.py audit-form` accepted this comparison. No audit record was written.
