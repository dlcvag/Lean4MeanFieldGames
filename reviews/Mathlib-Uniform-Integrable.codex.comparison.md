# Fidelity audit: Mathlib-Uniform-Integrable

## Source premises (recorded before inspecting definition bodies)

Source: pinned `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/UniformIntegrable.lean`, module documentation. The note metadata has `upstream: Mathlib` and `sources: []`; there is no cited paper to verify in `literature/`, and no Mathlib source copy was found there. This is an upstream-definition audit, not attribution to a textbook.

For a family f indexed by ι, exponent p and measure μ, require a.e. strong measurability of every member, the uniform small-set condition, and one finite upper bound on all Lp sizes. The bound may depend on the family, p and μ, but not on i. The source calls this the probability-theoretic definition; its parameters are not limited to a probability measure.

Verdict: PASS — The conjunction, the uniform finite bound and its measurability consequence match this pinned Mathlib.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification |
|---|---|
| Universe levels | typing |
| α : Type | source |
| β : Type | source |
| ι : Type | source |
| NormedAddCommGroup β | source |
| MeasurableSpace α | source |
| f : ι → α → β | source |
| p : ℝ≥0∞ | source |
| μ : Measure α | source |
| ε : ℝ≥0∞, limit variable tending to 0 | source |
| i : ι, universally indexed supremum | source |
| s : Set α, arbitrary subset | source |
| μ s ≤ ε, supremum condition | source |
| ε > 0 in the equivalent tolerance formulation | source |
| δ : ℝ≥0∞, existential radius | source |
| δ > 0 | source |
| μ s ≤ δ in the tolerance formulation | source |
| C : ℝ≥0, existential uniform bound | source |
| i : ι in the bound, universally quantified | source |
| eLpNorm (f i) p μ ≤ C | source |

## Source against note; note against Lean

`.lake/packages/mathlib/Mathlib/MeasureTheory/Function/UniformIntegrable.lean:72` is exactly `UnifIntegrable f p μ ∧ ∃ C : ℝ≥0, ∀ i, eLpNorm (f i) p μ ≤ C`. The source overview separately mentions measurability, but in this pinned version it is implied by the bound because `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean:92` returns ∞ on functions that are not a.e. strongly measurable. Thus the note correctly omits an explicit redundant measurability conjunct and correctly derives MemLp for each member. No older version of the definition is being substituted.

The same C works for all i and may depend on f, p and μ. The small-set δ likewise cannot depend on i or s. The predicate imposes no restriction to probability or finite measures. The supplementary tail equivalence is explicitly restricted to finite measure and 1≤p<∞, matching `uniformIntegrable_iff` at line 816. Its source uses indicator functions on norm-tail sets; the note uses restriction and the pth-power tail. For a.e. strongly measurable functions the norm tail is measurable up to a null set, and indicator/restricted norm integrals coincide. Replacing a threshold by its pth power and taking a fixed positive pth root preserves convergence to zero; this verifies the reformulation rather than assuming the two printed formulas identical.

## Separate definition verdicts

- Body: PASS. The small-set condition and finite nonnegative uniform bound are both required.
- Carrier/type: PASS. General index type, arbitrary measure, normed additive commutative target and all extended nonnegative exponents match.
- Representative independence: PASS. Both global and restricted eLpNorms are invariant under a.e. replacement of each member.
- Characterization: PASS. It expresses the source's uniform Lp integrability condition, not mere boundedness. The false atomless p=∞ claim in the linked UnifIntegrable note is not used in this definition or the equivalence asserted here.
- Arbitrary choice: PASS. C is existential and not a selected output. There is no Classical.choose value on which the predicate depends; the eLpNorm fallback is explicitly explained.

## Boundary cases, vacuity and readability

An empty family satisfies both conjuncts with C=0, as stated. A nonempty family of zero real-valued functions also satisfies them on any measure. At p=0, the global finite bound still excludes non-a.e.-strongly-measurable members; it is not vacuous for arbitrary functions. At p=∞ the definition remains meaningful, but the finite-p tail characterization is not claimed. On a noncomplete measure space, a nonmeasurable function differing from zero only on a subset of a null measurable set is a.e. strongly measurable and satisfies the condition with C=0, verifying Behaviour. There is no use of a junk Bochner integral, no appeal to completeness of a target to define this norm-based predicate, and no claim that L¹ boundedness alone yields compactness. The Fidelity sentence is understood with the a.e. measurability already supplied in the Statement, not as a theorem for arbitrary nonmeasurable families.

## Mechanical and scope checks

`mfg.py coherence` reported two repository-wide failures (stale built book and status editions), and 380 upstream declarations without notes, but no warning for this declaration and no argument-free `Prop` warning. No records or generated editions were changed. There is no project-defined structure or bundle to unfold. This is an upstream definition with no challenge, not a weak theorem substituted for a full target. There is no derivative, compact-support density statement or scalar-dual identification. No inference of weak sequential compactness from mere L¹ boundedness is made. No other comparison was consulted. Validation: `mfg.py audit-form`.
