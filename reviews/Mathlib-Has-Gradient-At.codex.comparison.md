# Fidelity audit: Mathlib-Has-Gradient-At

## Source premises (recorded before reading the note body or Lean declarations)

The note metadata identifies upstream Mathlib and has `sources: []`. There is no paper citation to verify in `literature/`. The source is the pinned upstream documentation in `.lake/packages/mathlib/Mathlib/Analysis/Calculus/Gradient/Basic.lean`, read separately from its declarations.

For 𝕜 = ℝ or ℂ, a Hilbert space F over 𝕜, scalar function f : F → 𝕜, vector f′ and point x, having gradient f′ means f(x+h)=f(x)+⟨f′,h⟩+o(h). The quantification is over all increments approaching zero. It asserts differentiability rather than equating a vector to a totalized derivative.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| 𝕜 : Type | typing |
| F : Type | typing |
| RCLike 𝕜 | source |
| NormedAddCommGroup F | standing |
| InnerProductSpace 𝕜 F | source |
| CompleteSpace F | source |
| f : F → 𝕜 | source |
| f′ : F | source |
| x : F | source |
| x′ : F, variable tending to x in the asymptotic formulation | source |

## Comparison and definition checks

Verdict: PASS

Source against note: both specify a Hilbert space over ℝ or ℂ, a scalar-valued function, point x and proposed gradient f′. The note preserves the order of the two inner-product arguments. In the complex case this means the derivative is complex-linear in its increment, not merely a real derivative of a complex-valued function.

Note against Lean: `.lake/packages/mathlib/Mathlib/Analysis/Calculus/Gradient/Basic.lean:72` uses `HasGradientAtFilter f f′ x (𝓝 x)`, whose body at line 60 is the Fréchet derivative predicate with `toDual 𝕜 F f′`. The equivalence to `HasFDerivAt` is explicit at line 107. `.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/Dual.lean:175` identifies application of toDual with ⟪f′,v⟫. Completeness is a genuine binder of this Riesz-based implementation, as the note says.

Definition body: PASS. Carrier/type: PASS, a Prop with a candidate vector, not a vector-returning function. Representative independence: PASS/not a quotient; it depends on the germ of f at x and the given Hilbert structure. Characterization: PASS, exactly the derivative-as-inner-product condition and its little-o expansion. Arbitrary choice: PASS; it does not use the default derivative to declare a gradient exists. The Riesz construction is uniquely characterized by the pairing, so noncomputability does not introduce an arbitrary gradient.

Vacuity and junk: constant real functions have gradient zero; real f(t)=|t| at zero has no gradient, even though a totalized fderiv returns zero there. Uniqueness follows from uniqueness of the derivative and injectivity of toDual. For a given f and x the proposed gradient can depend on f and x; there is no uniform constant or unrelated witness. Full-neighborhood differentiation avoids the nonunique derivative issue for thin restricted domains. No dimension or finite-dimensional restriction is hidden, and this is the complete advertised predicate rather than a weakened target.

## Mechanical checks and scope

All binders above are those of the pinned upstream declaration, with internal quantifiers listed where needed. Universe levels are typing parameters. No project-defined structure or bundle occurs, so there are no hidden project fields to classify; upstream Lp, continuous-linear-map, topology and measure bundles have their usual meanings described above. Default measure arguments are elaboration defaults, not extra hypotheses.

For mechanical warnings I ran the exact read-only `coherence.disguised_theorems` checker used by `mfg.py coherence`, restricted to these ten notes and the existing production export, without invoking its rebuild/record-loading wrapper. Each of the ten declarations is present and has an empty project-local closure; the checker returned no warnings. No argument-free project Prop is hidden in these definitions. I did not run a rebuild or read another auditor's comparison. These are upstream definitions with no challenge, not theorem proofs awaiting kernel validation.

The remaining known traps (compact support versus support inside an open domain, identification of the full L∞ dual, and weak subsequences from mere L1 boundedness) are not asserted here. Where relevant, vector-valued and representative issues are addressed explicitly above. No source misprint is being silently repaired, and no external paper correspondence is claimed.

Validation: `mfg.py audit-form` accepted this comparison. No audit record was written.
