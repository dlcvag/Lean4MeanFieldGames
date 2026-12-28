# Fidelity audit: Mathlib-Convolution

## Source premises (recorded before reading the note body or Lean declarations)

The note metadata identifies upstream Mathlib and has `sources: []`. There is no paper citation to verify in `literature/`. The source is the pinned upstream documentation in `.lake/packages/mathlib/Mathlib/Analysis/Convolution.lean`, read separately from its declarations.

For functions f : G → E and g : G → E′, a continuous bilinear multiplication L into a normed target, and a measure μ on the additive domain G, define at every x the Bochner integral of t ↦ L(f(t),g(x−t)). Haar measure and group assumptions serve subsequent theorems; the definition itself can have weaker assumptions. Actual existence is separately expressed by ConvolutionExistsAt; the integral uses the upstream totalized convention.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| 𝕜 : Type | typing |
| G : Type | typing |
| E : Type | typing |
| E′ : Type | typing |
| F : Type | typing |
| NormedAddCommGroup E | standing |
| NormedAddCommGroup E′ | standing |
| NormedAddCommGroup F | standing |
| NontriviallyNormedField 𝕜 | standing |
| NormedSpace 𝕜 E | source |
| NormedSpace 𝕜 E′ | source |
| NormedSpace 𝕜 F | source |
| MeasurableSpace G | source |
| Sub G | typing |
| f : G → E | source |
| g : G → E′ | source |
| L : E →L[𝕜] E′ →L[𝕜] F | source |
| μ : Measure G | source |
| x : G, evaluation point | source |
| t : G, integration variable | source |
| NormedSpace ℝ F | standing |

## Comparison and definition checks

Verdict: PASS

Source against note: the integrand order is f(t) followed by g(x−t), with bilinear L. The note correctly distinguishes a mere subtraction operation from the Haar/group assumptions of later convolution theorems. It explicitly discloses both nonintegrability and incomplete-target zero fallbacks. Its scalar wording should be read with the displayed `NontriviallyNormedField` convention of this upstream file, rather than as an extension to trivially normed fields.

Note against Lean: `.lake/packages/mathlib/Mathlib/Analysis/Convolution.lean:401` is the lambda x followed by exactly this Bochner integral. The context at line 104 fixes a nontrivially normed field; line 397 adds the real normed-space structure on F. There is no completeness hypothesis, no measurability of subtraction, no translation invariance, and no commutation-of-scalars assumption needed merely to define the expression.

Definition body: PASS. Carrier/type: PASS, a total function G → F with the displayed structures. Representative independence: PASS as an operation on actual functions, not on a quotient. An a.e.-representative independence theorem for g would need hypotheses on t ↦ x−t and μ; the note does not assert one. Characterization: PASS for the explicitly totalized convolution, and for the classical integral when F is complete and the integrand is integrable. Arbitrary choice: PASS; the definition has a specified fallback 0, and no unconstrained chosen value is presented as an analytic integral.

Junk values are documented accurately: `.lake/packages/mathlib/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean:203` proves `integral_undef`, and line 215 proves `integral_of_not_completeSpace`. As a useful boundary check, f=g=1 on ℝ with Lebesgue measure and scalar multiplication gives a nonintegrable constant integrand, hence totalized convolution zero. This is not evidence of classical convergence. Nonvacuous genuine examples include integrable compactly supported real functions and the zero integrand. The note advertises a definition used in Young inequalities, not an unconditional proof of those inequalities. Its explicit totalization distinguishes it from an assertion of pointwise existence.

## Mechanical checks and scope

All binders above are those of the pinned upstream declaration, with internal quantifiers listed where needed. Universe levels are typing parameters. No project-defined structure or bundle occurs, so there are no hidden project fields to classify; upstream Lp, continuous-linear-map, topology and measure bundles have their usual meanings described above. Default measure arguments are elaboration defaults, not extra hypotheses.

For mechanical warnings I ran the exact read-only `coherence.disguised_theorems` checker used by `mfg.py coherence`, restricted to these ten notes and the existing production export, without invoking its rebuild/record-loading wrapper. Each of the ten declarations is present and has an empty project-local closure; the checker returned no warnings. No argument-free project Prop is hidden in these definitions. I did not run a rebuild or read another auditor's comparison. These are upstream definitions with no challenge, not theorem proofs awaiting kernel validation.

The remaining known traps (compact support versus support inside an open domain, identification of the full L∞ dual, and weak subsequences from mere L1 boundedness) are not asserted here. Where relevant, vector-valued and representative issues are addressed explicitly above. No source misprint is being silently repaired, and no external paper correspondence is claimed.

Validation: `mfg.py audit-form` accepted this comparison. No audit record was written.
