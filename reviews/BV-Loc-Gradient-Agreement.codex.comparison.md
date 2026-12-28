# Fidelity audit by codex

## Source reconstruction (written before opening the note or Lean)

Source checked in the shared checkout's `literature/books/foundations/EvansGariepy2015.pdf`,
revised edition, bibliography key `evansgariepy2015`. The worktree has no local
literature directory. The book's introductory Warnings distinguish summability
(finite absolute integral) from its broader word integrability, and keep actual
functions rather than identifying almost-everywhere equal representatives.
All almost-everywhere statements below concern Lebesgue measure unless specified.

Section 5.1, Theorem 5.1 and subsequent notation, pp. 194–198: U is any
open subset of R^n; f is locally summable on U and has finite distributional
variation on every open V compactly contained in U. A locally finite Radon
variation measure and measurable unit polar field represent -integral f div phi
for every C1 vector field compactly supported inside U. The resulting vector
measure is the distributional derivative. Agreement with a measure-valued
weak-gradient definition is a consequence, not a separate numbered theorem.
It requires equality on all admissible tests and local finiteness, not merely
existence of an unrelated measure. Witnesses depend on f and U.

## Verdict and comparisons

Verdict: PASS

This is explicitly tagged `project-lemma`, and its Fidelity section correctly
says it is not a printed theorem. Section 7 of `plan.md`, "A project lemma may
be approved", applies. It faithfully bridges the locally finite derivative of
Evans–Gariepy pp. 195–196 to the project's finite vector-measure predicate.
No claim that the source prints this exact generality is made. The body of the
Statement, unlike the summary's shorthand Radon wording, allows any U and any
Borel μ satisfying the displayed conditions; that is what Lean states.

Read `lean/AnalysisBase/BoundedVariation/StructureTheorem.lean:81`, its proof,
`Challenges/AnalysisBase/BoundedVariation/StructureTheorem.lean:103`, and
`lean/AnalysisBase/Spec/BoundedVariation/Basic.lean:26`–the end of that file.
The open V, finite μ(V), f integrable on V, sign, full gradient predicate, support
condition and exact total mass agree with the note. The mass is μ(V), not μ(U)
or an arbitrary upper bound. Nothing assumes f is smooth or assumes the desired
weak derivative on V outright.

## Binder and expanded-field table

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ`: Euclidean dimension, including the harmless singleton case | standing |
| `E d`: real Euclidean norm, inner product and Lebesgue measure | standing |
| `U : Set (E d)`: arbitrary ambient set | ruled (plan.md, section 7, project lemmas) |
| `f : E d → ℝ`: arbitrary function with the stated local condition | ruled (plan.md, section 7, project lemmas) |
| `μ : Measure (E d)`: positive Borel measure | source |
| `σ : E d → E d`: polar field | source |
| `hσm`: a.e. strong measurability of σ | source |
| `hσ`: norm one μ-a.e. | source |
| `hσ.x`: μ-a.e. point | source |
| `hrep`: integration by parts identity for all admissible tests | source |
| `hrep.φ`: arbitrary ambient vector test | source |
| `hrep.ContDiff ℝ 1 φ` | source |
| `hrep.HasCompactSupport φ` | source |
| `hrep.tsupport φ ⊆ U` | source |
| `V : Set (E d)`: localization domain | source |
| `hV`: V is open | source |
| `hVU`: V contained in U | source |
| `hμV`: μ(V) finite, the announced finite-measure case | ruled (plan.md, section 7, project lemmas) |
| `hfV`: f integrable on V, the announced finite BV case | ruled (plan.md, section 7, project lemmas) |
| `HasBVGradient.Ω`: V | source |
| `HasBVGradient.u`: f | source |
| `HasBVGradient.D`: the specified measure (μ restricted to V).withDensityᵥ σ | source |
| `HasBVGradient` integrability conjunct for f | source |
| `HasBVGradient` finite total variation conjunct | source |
| `HasBVGradient` zero variation off V conjunct | source |
| `HasBVGradient.φ`: every ScalarTest in V | source |
| `HasBVGradient` integrability of φ against D.variation | source |
| `HasBVGradient.i : Fin d`: every coordinate | source |
| `HasBVGradient` integrability of f times the ith derivative of φ | source |
| `HasBVGradient` signed coordinate integration by parts identity | source |
| `ScalarTest.d`: ambient dimension | source |
| `ScalarTest.Ω`: V | source |
| `ScalarTest.val`: scalar test function | source |
| `ScalarTest.regular`: C1 regularity | source |
| `ScalarTest.compact`: compact support | source |
| `ScalarTest.inside`: topological support inside V | source |
| `coordDeriv.f`: scalar test being differentiated | source |
| `coordDeriv.i`: coordinate direction | source |
| `coordDeriv.x`: evaluation point | source |
| `div.φ`: vector field being differentiated | source |
| `div.x`: evaluation point | source |
| Implicit dimension indices of HasBVGradient, coordDeriv and div | typing |


## Independent proof sketch and allowed generality

Set ν=μ restricted to V. The field σ is ν-a.e. strongly measurable and has norm
one, and ν is finite, hence σ is genuinely ν-integrable. Its density vector
measure D has variation norm(σ)ν=ν. This proves both mass conclusions and the
integrability of every bounded scalar test against the variation.
For any ScalarTest φ in V and coordinate i, the vector field Φ=φ e_i is C1,
compactly supported inside V and thus inside U. Its divergence is ∂iφ. That
derivative is bounded, with support contained in the support of φ, so f∂iφ
is integrable on V. The given identity for Φ reduces to
integral_V f∂iφ = -integral_V φ σ_i dμ = -(integral φ dD)_i.
This proves every conjunct of HasBVGradient.

No openness or even measurability of U is needed for these localized tests:
the integrands vanish outside the measurable open subset V, which is contained
in U. Restricting the integrals to U or V therefore gives the same genuine
integral for these tests. The hypothesis could involve a junk integral for
some unrelated U-supported test if data are uncontrolled away from V, but
no such value is used to infer the conclusion. Thus the project-lemma
generality is justified and does not hide an excess premise.

## Definitions, representatives and nonvacuity

- Body: PASS for E, coordDeriv, div, ScalarTest and HasBVGradient. The latter
  contains integrability, finite variation, zero mass outside V and all coordinate
  test identities, so it characterizes the finite distributional gradient.
- Carrier/type: PASS. The function and finite vector measure use R^d, with the
  necessary finite-dimensional Banach structure. Formula D(A)=integral_(A∩V) σ dμ
  is understood on Borel sets A, the domain of a Borel vector measure.
- Representative independence: PASS. Changing f Lebesgue-a.e. on V or σ
  ν-a.e. changes neither the distributional identity nor the density measure.
- Characterization: PASS. The scalar tests span all coordinate vector tests;
  the full identity, rather than a single moment, is required.
- Arbitrary choice/junk: PASS. I checked Mathlib's `Measure.withDensityᵥ`
  in `Mathlib/MeasureTheory/VectorMeasure/WithDensity.lean:45`: it **does** fall
  back to zero when the density is not integrable, but ν-integrability proved
  above rules out that branch here. It also assigns zero on nonmeasurable sets,
  which is the vector-measure carrier convention, not a claim about integrals
  over arbitrary nonmeasurable sets. `fderiv` acts only on C1 tests.

The pair f=0, μ=0, σ=0 on any open V witnesses satisfiability. A substantive
example is f(x)=x_1, μ=Lebesgue measure and σ=e_1, with V a bounded open ball
and U all of R^d: D has positive finite mass μ(V). Neither global finite mass
nor zero mass off U is accidentally required. Empty V and d=0 give the correct
zero gradient and zero mass (unit density in the zero space forces μ=0).

D is explicitly specified by μ,σ,V; no hidden existence constant occurs.
The result is a clearly identified bridge, not a replacement for the full
structure theorem. Compact topological support is inside V, not merely compact
support relative to a restricted measure. No false scalar duality, L1 weak
compactness claim, or unrestricted infinite-dimensional vector target enters.

## Mechanical checks

`mfg.py coherence` completed with 1654 notes and 0 problems. The only notice was
383 upstream declarations without notes; no closed-Prop or statement-specific
warning was printed for this result. I checked the definition bodies too. The
production and challenge signatures are identical after whitespace normalization.
No new compilation, kernel replay or challenge check is asserted by this audit.
No other system's comparison and no seeded expected verdict was read.
Form validation: `mfg.py audit-form` (run after completing this comparison).
