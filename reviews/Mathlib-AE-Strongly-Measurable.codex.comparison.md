# Fidelity audit: Mathlib-AE-Strongly-Measurable

## Source premises (recorded before inspecting definition bodies)

Source: pinned `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/StronglyMeasurable/AEStronglyMeasurable.lean`, module documentation. The note metadata has `upstream: Mathlib` and `sources: []`; there is no cited paper to verify in `literature/`, and no Mathlib source copy was found there. This is an upstream-definition audit, not attribution to a textbook.

For a function f from a measurable domain to a topological target, and a measure μ, there exists a strongly measurable function g such that f = g μ-almost everywhere. Strong measurability means pointwise approximation by a sequence of simple functions. The witness g may depend on f and μ; there is no uniform witness across functions.

Verdict: PASS — The existential definition and both σ-algebra parameters are explicitly accounted for.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification |
|---|---|
| Universe levels | typing |
| α : Type | source |
| β : Type | source |
| TopologicalSpace β | source |
| m : MeasurableSpace α (approximation) | source |
| m₀ : MeasurableSpace α (measure) | source |
| f : α → β | source |
| μ : Measure[m₀] α | source |
| g : α → β, existential witness | source |
| StronglyMeasurable[m] g | source |
| f =ᵐ[μ] g | source |
| fs : ℕ → SimpleFunc α β, existential sequence | source |
| x : α, universally quantified convergence point | source |
| Tendsto (fun n => fs n x) atTop (nhds (g x)) | source |

## Source against note; note against Lean

The declaration's own documentation, immediately above `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/StronglyMeasurable/AEStronglyMeasurable.lean:67`, refines the module overview: approximation may use a separately specified σ-algebra. The body is exactly `∃ g, StronglyMeasurable[m] g ∧ f =ᵐ[μ] g`. `StronglyMeasurable` in `Function/StronglyMeasurable/Basic.lean:65` means an existential sequence of simple functions converging at every point. The note's Statement gives the usual common-σ-algebra case, and Behaviour explicitly supplies the full two-σ-algebra version and a distinguishing example. Thus the usual presentation does not silently discard the extra parameter.

## Separate definition verdicts

- Body: PASS. It is existence of a strongly measurable modification, not pointwise measurability of the original function.
- Carrier/type: PASS. A topological codomain is enough; no codomain measurable-space instance or separability is built into this definition.
- Representative independence: PASS. Replacing f by an a.e. equal function preserves the predicate by transitivity of a.e. equality, using the same g.
- Characterization: PASS. The simple-function approximation and a.e. equality are both required. The note confines its Pettis equivalence to separable metrizable Borel targets and the shared-σ-algebra case.
- Arbitrary choice: PASS. Existence is asserted, not a specified selected g. Any witness establishes the same proposition; limits need not be unique in a general topological space.

## Boundary cases, vacuity and readability

Constant real-valued functions witness satisfiability for every measure. At μ=0 every given function admits a constant modification when the domain is inhabited (its value supplies a target point); on an empty domain the unique function is already simple. The note's zero-measure qualifications are therefore sound. On two points with full counting measure, real-valued identity is strongly measurable for the full σ-algebra, but cannot agree a.e. with a limit of trivial-σ-algebra simple functions, since these and their real limits are constant. This verifies the note's warning about distinct σ-algebras. There are no integral junk values. The witness g and its approximating sequence may depend on f, μ and m; there is no false uniformity assertion.

## Mechanical and scope checks

`mfg.py coherence` completed with two repository-wide failures: the built book edition and built status edition are out of date. It also reported 380 upstream declarations without notes. It emitted no warning for this declaration, including no argument-free `Prop` in its closure. These are read-only observations; no book, ledger or audit records were regenerated. No project-defined structure or bundle occurs in this definition. The upstream structures are identified in the binder table; there is no hidden project hypothesis.

This is a definition, not a theorem substituted for a requested result; there is no challenge or missing theorem target to compare. No derivative, compact-support density assertion, scalar-dual identification, or weak-subsequence conclusion occurs. In particular, this note does not turn boundedness in L¹ into weak compactness. The checks below address the relevant vector-valued and totalization issues. No other comparison was consulted. Validation: `mfg.py audit-form`.
