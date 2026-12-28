# Fidelity audit: Mathlib-E-Lp-Norm

## Source premises (recorded before inspecting definition bodies)

Source: pinned `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean`, module documentation. The note metadata has `upstream: Mathlib` and `sources: []`; there is no cited paper to verify in `literature/`, and no Mathlib source copy was found there. This is an upstream-definition audit, not attribution to a textbook.

For a function f, measure μ and exponent p in the extended nonnegative reals, assign zero at p=0, the pth root of the integral of the pth power of its norm when 0<p<∞, and the essential supremum at p=∞. Values may be infinite. The separately documented MemLp predicate adds a.e. strong measurability and finiteness; those are not premises for evaluating eLpNorm.

Verdict: PASS — The note follows the precise pinned definition, including its outer measurability test.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification |
|---|---|
| Universe levels | typing |
| α : Type | source |
| ε : Type | source |
| ENorm ε, with field enorm : ε → ℝ≥0∞ | source |
| TopologicalSpace ε | source |
| MeasurableSpace α | source |
| f : α → ε | source |
| p : ℝ≥0∞ | source |
| μ : Measure α | source |
| AEStronglyMeasurable f μ (branch test, not a premise) | source |
| p = 0 (branch test) | source |
| p = ∞ (branch test) | source |
| a : α in the lower integral / essential supremum | source |

## Source against note; note against Lean

The source reconstruction above records the module overview, which omits an important condition. The declaration's own docstring and body at `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean:88`–98 explicitly put `AEStronglyMeasurable f μ` OUTSIDE the exponent cases and return ∞ if it fails. This pinned source, rather than an older remembered definition of eLpNorm, is decisive. The note matches that ordering exactly. In particular, even p=0 returns ∞ for a function failing a.e. strong measurability. `eLpNorm'` at line 69 uses the lower integral and real powers, and `eLpNormEssSup` at line 77 uses the essential supremum. The note also correctly describes `ENorm` as merely an extended-valued map: see `.lake/packages/mathlib/Mathlib/Analysis/Normed/Group/Defs.lean:74`.

## Separate definition verdicts

- Body: PASS. All branches, the real conversion of p, lower integral and essential supremum match.
- Carrier/type: PASS. Output is ℝ≥0∞. Input needs a topology and an ENorm map, not continuity of that map or a vector-space structure.
- Representative independence: PASS. A.e. equality preserves a.e. strong measurability, the pointwise enorm a.e., its lower integral and essential supremum. Thus the output is a.e.-invariant although f itself is not a quotient input.
- Characterization: PASS. The note calls this a functional in the weak ENorm setting and reserves the seminorm laws for normed targets and p≥1. Its p=1/2 two-point counterexample gives 4 versus 1+1 and is correct.
- Arbitrary choice: PASS. Classical decidability selects the mathematically determined branch, not an arbitrary witness. The explicit ∞ fallback is fully disclosed.

## Boundary cases, vacuity and readability

Zero real-valued functions on any measure space give value zero at every p. The finite-exponent branch is reached only for p neither zero nor infinity, so p.toReal>0 and the reciprocal is not division-by-zero junk. The infinite exponent is handled separately and never interpreted by infinity.toReal=0. The nonmeasurability fallback is a convention rather than the lower integral's value; the note correctly says finite eLpNorm forces a.e. strong measurability. No continuity or triangle law for an arbitrary ENorm is inferred. No constants or uniform existential estimates are being asserted.

## Mechanical and scope checks

`mfg.py coherence` completed with two repository-wide failures: the built book edition and built status edition are out of date. It also reported 380 upstream declarations without notes. It emitted no warning for this declaration, including no argument-free `Prop` in its closure. These are read-only observations; no book, ledger or audit records were regenerated. No project-defined structure or bundle occurs in this definition. The upstream structures are identified in the binder table; there is no hidden project hypothesis.

This is a definition, not a theorem substituted for a requested result; there is no challenge or missing theorem target to compare. No derivative, compact-support density assertion, scalar-dual identification, or weak-subsequence conclusion occurs. In particular, this note does not turn boundedness in L¹ into weak compactness. The checks below address the relevant vector-valued and totalization issues. No other comparison was consulted. Validation: `mfg.py audit-form`.
