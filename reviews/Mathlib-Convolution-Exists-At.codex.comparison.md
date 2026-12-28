# Fidelity audit: Mathlib-Convolution-Exists-At

## Source premises (recorded before inspecting definition bodies)

Source: pinned `.lake/packages/mathlib/Mathlib/Analysis/Convolution.lean`, module documentation. The note metadata has `upstream: Mathlib` and `sources: []`; there is no cited paper to verify in `literature/`, and no Mathlib source copy was found there. This is an upstream-definition audit, not attribution to a textbook.

For functions f and g on a domain with subtraction, a point x, a continuous bilinear multiplication L and a measure μ, require integrability in t of L(f(t),g(x−t)). The source discusses groups and Haar measure for convolution theory, explicitly allowing weaker conditions for individual definitions/results. This is a property at the specified x, not at all points; it does not assert continuity or global integrability.

Verdict: PASS — The integrand and its pointwise integrability match; completeness limitations are explicit.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification |
|---|---|
| Universe levels | typing |
| 𝕜 : Type | source |
| G : Type | source |
| E : Type | source |
| E′ : Type | source |
| F : Type | source |
| NormedAddCommGroup E | source |
| NormedAddCommGroup E′ | source |
| NormedAddCommGroup F | source |
| NontriviallyNormedField 𝕜 | typing |
| NormedSpace 𝕜 E | source |
| NormedSpace 𝕜 E′ | source |
| NormedSpace 𝕜 F | source |
| MeasurableSpace G | source |
| Sub G | source |
| f : G → E | source |
| g : G → E′ | source |
| x : G | source |
| L : E →L[𝕜] E′ →L[𝕜] F | source |
| μ : Measure G | source |
| t : G, bound integrand variable | source |
| AEStronglyMeasurable of the integrand | source |
| Finite lower integral of its norm | source |

## Source against note; note against Lean

`.lake/packages/mathlib/Mathlib/Analysis/Convolution.lean:154` is exactly `Integrable (fun t => L (f t) (g (x - t))) μ`. The normed field instance is the upstream continuous-linear-map API's nontrivially normed field, not a substantive premise in an implication proved here; the generated signature discloses this explicitly. The note spells out the remaining structures. No Haar, group, translation-invariance or measurable-subtraction assumption is required to FORM this integrability predicate. The module overview's Haar setting concerns subsequent convolution theory, and the declaration's own docstring gives this weaker integrability definition. L is an upstream bundled continuous bilinear map, with linearity and continuity in its iterated continuous-linear-map representation, not an unrestricted multiplication.

## Separate definition verdicts

- Body: PASS. The order f(t), g(x−t), the specified point x, map L and measure μ match.
- Carrier/type: PASS. The result is Prop, with normed source/target spaces and subtraction on G. There is no hidden completeness premise.
- Representative independence: PASS with the precise domain of the assertion. Inputs are functions, not quotient classes. It is invariant under a.e. equality of the resulting integrand, but arbitrary a.e. replacement of g need not preserve its composition with x−t without a nonsingularity assumption. The note does not claim otherwise.
- Characterization: PASS. The note expressly identifies the predicate with integrability of the integrand and limits actual integral-existence claims to Banach targets.
- Arbitrary choice: PASS. The predicate uses no selected integral value. A totalized convolution value is not its definition.

## Boundary cases, vacuity and readability

For real spaces and zero f or zero L the integrand is zero, giving nonvacuous examples on every measure space. Even there the actual convolution may equal zero: “not the default 0” refers to the valid integral branch, not a nonzero value. If the integrand is nonintegrable, the integral is zero by `.lake/packages/mathlib/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean:204`; incomplete targets return zero by line 215 even when the predicate holds. The note states both caveats. It asserts no uniform constants or global regularity. The vector-space assumptions on E, E′, F and bilinearity of L are explicit, so the usual vector-valued trap is addressed.

## Mechanical and scope checks

`mfg.py coherence` reported two repository-wide failures (stale built book and status editions), and 380 upstream declarations without notes, but no warning for this declaration and no argument-free `Prop` warning. No records or generated editions were changed. There is no project-defined structure or bundle to unfold. This is an upstream definition with no challenge, not a weak theorem substituted for a full target. There is no derivative, compact-support density statement or scalar-dual identification. No inference of weak sequential compactness from mere L¹ boundedness is made. No other comparison was consulted. Validation: `mfg.py audit-form`.
