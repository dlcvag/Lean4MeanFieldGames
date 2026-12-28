# Fidelity audit: Mathlib-AE-Eq-Fun-Cast

## Source premises (recorded before inspecting definition bodies)

Source: pinned `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/AEEqFun.lean`, module documentation. The note metadata has `upstream: Mathlib` and `sources: []`; there is no cited paper to verify in `literature/`, and no Mathlib source copy was found there. This is an upstream-definition audit, not attribution to a textbook.

For each measurable domain α, measure μ, topological target β and a.e. class f of a.e. strongly measurable functions, select a representative function α → β. The source documentation requires the representative to be constant when a constant representative exists. No nonzero-measure assumption is advertised. The choice need not reproduce an arbitrary input representative pointwise.

Process disclosure: the cast note was opened while locating its source, before this reconstruction. No other system’s comparison was read.

Verdict: PASS — The note accurately describes the noncanonical quotient representative, including the zero-measure exception.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification |
|---|---|
| Universe levels | typing |
| α : Type | source |
| β : Type | source |
| MeasurableSpace α | source |
| μ : Measure α | source |
| TopologicalSpace β | source |
| f : AEEqFun α β μ | source |
| Underlying representative h : α → β | source |
| AEStronglyMeasurable h μ in the quotient subtype | source |
| Equivalence relation: μ-a.e. equality | source |
| Existential b : β in the constant branch | source |
| f = mk (const α b) aestronglyMeasurable_const | source |

## Source against note; note against Lean

The exact definition is `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/AEEqFun.lean:132`. Its first branch tests whether the class equals a constant class, then uses `Classical.choose`; its second branch modifies `Quotient.out f` to a strongly measurable representative. The carrier is the quotient at line 105 of the subtype of a.e. strongly measurable functions, with a.e. equality as relation. The note describes both branches, rather than incorrectly identifying cast with the input function. `AEEqFun.stronglyMeasurable` directly proves the advertised regularity. The source's old module-summary reference to `toFun` is not the implementation name; the precise cast declaration resolves it.

## Separate definition verdicts

- Body: PASS. Both branches select a strongly measurable member of the given class.
- Carrier/type: PASS. A measurable domain and topological target suffice; no target Borel structure, norm or completeness is assumed.
- Representative independence: PASS. This is a function on the quotient, so equal classes have equal casts. Its equality to any input representative is only almost everywhere.
- Characterization: PASS. The note explicitly says chosen representative and explains the constant preference; it does not claim a canonical pointwise realization.
- Arbitrary choice: PASS as disclosed. Both branches use choice. The selected constant may depend on the class and all ambient structures, and need not remember the original constant when μ=0.

## Boundary cases, vacuity and readability

Take α a singleton, β=ℝ and μ its Dirac measure: constant classes give concrete nonvacuous examples. For μ=0, all constants have the same class, so a single cast cannot reproduce both the constant 0 and constant 1 pointwise. The note explicitly guards against this error; `coeFn_const_eq` at line 655 requires `NeZero μ`, whereas `coeFn_const_eq'` at line 664 merely supplies some constant. No junk integral or derivative is used. The empty-domain case is harmless; no global inhabitance assumption on β is necessary when an input class already exists. Pointwise evaluation of a chosen representative is meaningful, but only a.e. agreement with arbitrary inputs is guaranteed, as the note states.

## Mechanical and scope checks

`mfg.py coherence` completed with two repository-wide failures: the built book edition and built status edition are out of date. It also reported 380 upstream declarations without notes. It emitted no warning for this declaration, including no argument-free `Prop` in its closure. These are read-only observations; no book, ledger or audit records were regenerated. No project-defined structure or bundle occurs in this definition. The upstream structures are identified in the binder table; there is no hidden project hypothesis.

This is a definition, not a theorem substituted for a requested result; there is no challenge or missing theorem target to compare. No derivative, compact-support density assertion, scalar-dual identification, or weak-subsequence conclusion occurs. In particular, this note does not turn boundedness in L¹ into weak compactness. The checks below address the relevant vector-valued and totalization issues. No other comparison was consulted. Validation: `mfg.py audit-form`.
