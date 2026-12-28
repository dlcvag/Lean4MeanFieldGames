# Fidelity comparison (codex, 2026-11-23)

## Source reconstruction recorded before reading the statement or Lean

I checked `literature/books/foundations/Brezis2011.pdf`, Chapter 5, printed pp. 131-132, and Section 3.7, pp. 76-77. The bibliography key `brezisFunctionalAnalysisSobolev2010` resolves to the 2011 Springer book. Throughout Chapter 5 H is a real Hilbert space: a real vector space with a symmetric positive-definite bilinear scalar product, its associated norm, and completeness. Proposition 5.1 quantifies over every such H and concludes both uniform convexity and reflexivity. Uniform convexity means that for every positive separation epsilon there is a positive deficit delta, uniform in the two unit-ball vectors. Delta may depend on epsilon (the parallelogram proof even gives a universal Hilbert-space modulus), never on the chosen vectors. Reflexivity means surjectivity of the canonical isometric inclusion of H into its continuous double dual. No separability, finite dimension, or additional geometric premise is present.

## Source against note and note against Lean

The Statement reproduces both conclusions of Proposition 5.1 for arbitrary real Hilbert spaces. The production target and independent challenge have exactly the same binders and conjunction. Neither conclusion has been assumed as an input typeclass: UniformConvexSpace H is proved, and the only geometric input is InnerProductSpace R H together with completeness.

Mathlib's uniform-convexity class initially quantifies over unit-sphere vectors and bounds norm(x+y) by 2-delta. The source uses unit-ball vectors and the midpoint norm. For real normed spaces these are equivalent: the checked Mathlib lemma `exists_forall_closed_ball_dist_add_le_two_sub` passes from sphere to ball, and dividing the sum norm by 2 rescales delta. Conversely, the ball version immediately gives the sphere version. Thus this encoding does not lose the ball case. `NormedSpace.inclusionInDoubleDual` is defined as `ContinuousLinearMap.apply`: J(x)(f)=f(x) for continuous linear functionals f, so its surjectivity is exactly source reflexivity, not a statement about an algebraic dual or a chosen noncanonical isomorphism.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| H : Type* | source | Arbitrary Hilbert space H of Proposition 5.1. |
| [NormedAddCommGroup H] | standing | The additive group and inner-product-induced norm from Chapter 5. |
| [InnerProductSpace R H] | standing | The chapter's real positive-definite symmetric inner product. |
| [CompleteSpace H] | standing | Completeness in the source definition of Hilbert space. |
| ∀ epsilon : R in UniformConvexSpace.uniform_convex | source | Every requested positive vector separation. |
| 0 < epsilon | source | Positive separation is essential. |
| ∃ delta : R in UniformConvexSpace.uniform_convex | source | Uniform deficit witness, equivalent to twice the source's midpoint deficit. |
| 0 < delta | source | The deficit must be strictly positive. |
| ∀ x : H in uniform_convex | source | First vector, universally quantified after the deficit. |
| norm(x)=1 in uniform_convex | source | Sphere presentation of the equivalent unit-ball definition; equivalence checked above. |
| ∀ y : H in uniform_convex | source | Second vector, universally quantified after the deficit. |
| norm(y)=1 in uniform_convex | source | Same equivalent sphere presentation. |
| epsilon ≤ norm(x-y) in uniform_convex | source | Separation condition; non-strict versus strict convention is handled by a smaller positive epsilon. |
| ∀ Phi : StrongDual R (StrongDual R H) in Surjective | source | Every element of the continuous bidual. |
| ∃ x : H in Surjective | source | A representing vector with J(x)=Phi. |

No project-defined structure or bundle occurs in the statement. The uniform-convexity field listed above is a Mathlib conclusion, not a local hypothesis bundle.

## Witness dependencies and independent mathematical check

For each epsilon>0 the deficit may depend on epsilon and H's norm, but not on x or y. For Hilbert norms the parallelogram identity actually supplies a space-independent choice: for 0<epsilon≤2 take a positive deficit at most 2-2 sqrt(1-epsilon^2/4) in the sum-norm version; for epsilon>2 the separated unit-vector premise is impossible and any positive delta suffices. A choice smaller than the displayed positive value handles either strict/non-strict convention. The representing vector x in the second conclusion may depend on Phi and H. Completeness is used for reflexivity, via Milman-Pettis or the Hilbert representation theorem. This matches the source's order of quantification exactly.

As an independent proof sketch, the parallelogram identity gives norm((x+y)/2)^2 ≤ 1-epsilon^2/4 for unit-ball points separated by epsilon, producing uniform convexity. Milman-Pettis gives reflexivity of the resulting Banach space; alternatively apply Hilbert-space Riesz representation twice and identify the canonical evaluation map. The production proof invokes the inner-product UniformConvexSpace instance and the project Milman-Pettis theorem with these same hypotheses; it does not assume the desired surjectivity.

## Vacuity, junk values, readability, and known traps

H=R is a nontrivial witness to all input assumptions; every real l2 and Euclidean space is another. The zero space is also legitimate: the uniform-convexity sphere condition is vacuous there, while its bidual is zero and the evaluation map is genuinely onto. There is no false restriction excluding dimension zero or infinite dimension. No derivative, integral, division, or quotient representative appears in the statement, and no arbitrary choice masquerades as the canonical evaluation map. This is the complete pair of source conclusions, not only an auxiliary estimate. The standard Hilbert typeclasses are readable and needed for the declared setting. The result makes no claim that arbitrary L1 spaces are reflexive, no claim that the dual of L-infinity is L1, and uses no compact-support condition. The inner product and completeness supply exactly the vector-space structure needed.

## Mechanical warnings and verification limits

The root auditor ran read-only `python3 tools/mfg.py coherence` for this audit. It exited 1 because the built book is stale; its unrelated warnings concerned three GPSM notes with open tasks and upstream declarations without notes. It printed no warning for this statement, including no zero-argument Prop warning. No project-defined parameterless proposition occurs as an assumed hypothesis here. Production and challenge signatures were compared textually, and the relevant Mathlib definitions were inspected. No Lean rebuild, audit/approve/review, git write, or reading of another system's comparison was performed.

Verdict: PASS — Both source conclusions, their quantifiers, and the canonical bidual map agree with the note and Lean; the uniform-convexity encoding is equivalent to the source's convention.
