# Fidelity audit: Mathlib-Integrable

## Source premises (recorded before inspecting definition bodies)

Source: pinned `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/L1Space/Integrable.lean`, module documentation. The note metadata has `upstream: Mathlib` and `sources: []`; there is no cited paper to verify in `literature/`, and no Mathlib source copy was found there. This is an upstream-definition audit, not attribution to a textbook.

For a function f on a measure space with values in a normed target, integrability means BOTH a.e. strong measurability AND a finite integral of the norm. This is equivalent to membership in L¹ before passing to equivalence classes. No conclusion follows merely from a totalized Bochner integral having a finite value.

Verdict: PASS — The exact two conditions and the incomplete-target limitation are stated.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification |
|---|---|
| Universe levels | typing |
| ε : Type | source |
| TopologicalSpace ε | source |
| ContinuousENorm ε | source |
| Inherited enorm : ε → ℝ≥0∞ | source |
| continuous_enorm : Continuous enorm | source |
| α : Type | source |
| MeasurableSpace α | source |
| f : α → ε | source |
| μ : Measure α | source |
| AEStronglyMeasurable f μ (first conjunct) | source |
| HasFiniteIntegral f μ (second conjunct) | source |
| a : α under the lower norm integral | source |

## Source against note; note against Lean

The broad module overview mentions normed targets; the exact declaration uses `ContinuousENorm`, whose only additional field is continuity of the extended norm (`Analysis/Normed/Group/Defs.lean:111`). The note states that precise generality explicitly. `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/L1Space/Integrable.lean:58` defines the conjunction of a.e. strong measurability and `HasFiniteIntegral`. The latter, in `Function/L1Space/HasFiniteIntegral.lean:82`, is exactly the strict inequality between the lower norm integral and ∞. The equivalence with `MemLp f 1 μ` is the theorem at `Function/L1Space/Integrable.lean:66`.

## Separate definition verdicts

- Body: PASS. Both conjuncts are present; finiteness of a totalized Bochner integral is not substituted for the norm-integral condition.
- Carrier/type: PASS. This is a predicate on functions into a topological space with a continuous extended norm, without requiring linearity or completeness.
- Representative independence: PASS. A.e. equality preserves both conjuncts, hence the predicate.
- Characterization: PASS. For real Banach targets this is classical Bochner integrability. For the more general carrier the note expressly claims only those two conditions.
- Arbitrary choice: PASS. No chosen integral or selected value defines the predicate. An existential strongly measurable modification is used only propositionally.

## Boundary cases, vacuity and readability

For real targets, the zero function is integrable even on infinite measure spaces; the constant one on an infinite-measure space is not. On a zero measure every given function satisfies both conditions. In an incomplete normed space, take the space of finitely supported real sequences with ℓ¹ norm and f(n)=2^(-n-1)e_n on counting measure: it is strongly measurable and has summable norms, but the would-be integral has infinitely many nonzero coordinates. This verifies the warning in Fidelity. `.lake/packages/mathlib/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean:204` and line 215 confirm the nonintegrable and incomplete-target zero fallbacks. The note's Bochner-integral discussion is read in the normed vector-space setting where that integral is defined; it does not manufacture an integral on an arbitrary ENorm carrier. The distinction between an actual zero integral and a fallback zero is respected.

## Mechanical and scope checks

`mfg.py coherence` completed with two repository-wide failures: the built book edition and built status edition are out of date. It also reported 380 upstream declarations without notes. It emitted no warning for this declaration, including no argument-free `Prop` in its closure. These are read-only observations; no book, ledger or audit records were regenerated. No project-defined structure or bundle occurs in this definition. The upstream structures are identified in the binder table; there is no hidden project hypothesis.

This is a definition, not a theorem substituted for a requested result; there is no challenge or missing theorem target to compare. No derivative, compact-support density assertion, scalar-dual identification, or weak-subsequence conclusion occurs. In particular, this note does not turn boundedness in L¹ into weak compactness. The checks below address the relevant vector-valued and totalization issues. No other comparison was consulted. Validation: `mfg.py audit-form`.
