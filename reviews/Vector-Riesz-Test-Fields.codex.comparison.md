# Fidelity audit: Vector-Riesz-Test-Fields

Auditor: codex.

## Source reconstruction (written before opening the Lean or challenge)

Source checked directly in `literature/books/foundations/EvansGariepy2015.pdf`
(the shared main-checkout literature copy), revised edition. Theorem 1.38,
printed p. 59, quantifies over finite Euclidean dimensions n,m and every real
linear functional L on C_c(R^n;R^m) satisfying a bound on the unit ball of tests
supported in each compact K. The bound may depend on K. It produces a Radon
measure ν and a ν-measurable unit vector σ, with L(f)=∫f·σ dν for every compactly
supported continuous f. Definition 1.30 identifies ν on open V as the supremum
of L over unit tests supported in V. It does not represent arbitrary functionals
on C_b on every bounded continuous function, nor assert global finite mass
without a global bound. The vector norm is Euclidean.

Chapter 5 assumes U open in R^n (printed p. 193). Theorem 5.1, pp. 194–195,
assumes f∈BV_loc(U), constructs L(φ)=-∫f div φ for every φ∈C_c^1(U;R^n),
and uses local sup-norm bounds to extend L uniquely to C_c(U;R^n).
The displayed proof proves existence by Theorem 1.38; it does not print a
separate vector-measure fundamental lemma or a general intermediate-test-space
theorem. Measures live on U; their zero extensions have no mass on Uᶜ.

For a norm-bounded functional on a test subspace containing smooth compact
fields and contained in continuous compact fields on U, uniform density gives
its extension and a representing measure of mass equal to its operator norm.
This consequence needs the test space to contain all smooth coordinate tests;
uniqueness requires measures supported in U. The measure must work for every
field in the fixed space, not depend on the individual field. The source's
BV function is not needed for this abstract consequence.

## Verdict and source-to-note comparison

Verdict: PASS

This is a correctly identified project consequence of the source's Riesz
representation argument. The note explicitly replaces C_c^1(U;R^d) by an
intermediate test space, states a global sup-norm bound, and requires finite
variation and no mass outside U. It claims an abstract test-field theorem,
not the full locally finite BV structure theorem. The source's BV hypothesis
is an application producing a locally bounded functional, not an additional
hypothesis needed in this abstract result. The generalization to intermediate
spaces is justified below, independently of the implementation. The citation
to the proof on pp. 194–195 correctly identifies its C_c^1 setting.

## Binder classification

There are no project-defined structures in this statement's closure.
`Submodule`, bounded continuous maps, continuous linear maps, vector
measures, and their structural fields are Mathlib bundles.

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ`, common Euclidean domain and target dimension | standing |
| `Ω : Set (𝔼 d)` | source |
| `hΩ : IsOpen Ω` | standing |
| `T : Submodule ℝ (𝔼 d →ᵇ 𝔼 d)` | ruled (plan.md section 14 and section 7, project consequence and functional-analysis generalization proved below) |
| universal `f : 𝔼 d →ᵇ 𝔼 d` in `hTΩ` | typing |
| membership `f ∈ T` in `hTΩ` | typing |
| `HasCompactSupport f` required by `hTΩ` | source |
| `tsupport f ⊆ Ω` required by `hTΩ` | source |
| universal `g : 𝔼 d →ᵇ 𝔼 d` in `hT` | typing |
| `ContDiff ℝ ∞ g` in `hT` | ruled (plan.md section 14 and section 7, smooth-test density consequence) |
| `HasCompactSupport g` in `hT` | source |
| `tsupport g ⊆ Ω` in `hT` | source |
| conclusion `g ∈ T` of `hT` | ruled (plan.md section 14 and section 7, intermediate-space consequence) |
| `Λ : T →L[ℝ] ℝ`, real linearity and global norm boundedness | ruled (plan.md section 7, finite-mass project consequence) |
| existential `D : VectorMeasure (𝔼 d) (𝔼 d)` | source |
| `D.variation univ = ENNReal.ofReal ‖Λ‖` | ruled (plan.md section 7, norm/variation consequence proved below) |
| `D.variation Ωᶜ = 0` | standing |
| universal `f : T` in the representation clause | source |
| coordinate sum binder `i : Fin d` | typing |
| integral binder `x : 𝔼 d` | typing |
| representation equality for every `f` | source |
| universal comparison measure `D'` | ruled (plan.md section 7, uniqueness consequence proved below) |
| `D'.variation univ < ⊤` | ruled (plan.md section 7, finite-mass uniqueness consequence) |
| `D'.variation Ωᶜ = 0` | standing |
| universal `f : T` in the comparison representation | source |
| same representation equality for `D'` | source |
| conclusion `D' = D` | ruled (plan.md section 7, uniqueness consequence proved below) |

Submodule's carrier, zero/addition/scalar closure are exactly the stated
linear-subspace condition. Bounded continuous maps encode a function,
continuity and boundedness; the continuous linear map encodes linearity
and continuity. Vector measures encode a set function, zero at the empty
set, countable additivity and a conventional zero on nonmeasurable sets.
No field assumes existence, uniqueness, or the norm identity being proved.

## Note-to-Lean and independent proof

`lean/AnalysisBase/FunctionalAnalysis/VectorRieszOpen.lean:281` agrees with
`Challenges/AnalysisBase/FunctionalAnalysis/VectorRiesz.lean:55` and the
note. D is a single measure depending on d,Ω,T,Λ, chosen before f and D'.
The witnesses introduced by Hahn–Banach need not be canonical; uniqueness
makes the restriction representing Λ canonical. No dimension-dependent
constant is lost: the mass equals exactly the operator norm, not d times
that norm or a sum of coordinate masses.

Proof sketch: Hahn–Banach extends Λ to C_b with norm ‖Λ‖. Restrict that
extension to C_c and apply Theorem 1.38. The variation supremum gives an
ambient measure of mass at most ‖Λ‖; restriction to Ω preserves every
T-pairing. The estimate |∫f·dD|≤‖f‖∞|D|(R^d) gives the opposite norm bound.
For uniqueness, subtract two candidate measures. Tests φe_i belong to T
for every smooth scalar φ compactly supported in Ω. Each coordinate of
the difference vanishes on all such tests. Uniform approximation gives
vanishing on continuous compact tests, and finite Borel regularity on
Euclidean space gives zero on all Borel subsets of Ω. The exterior-mass
condition gives zero globally. This also proves the asserted intermediate-
space generalization, with an identified use for C_c^1 and C_c^∞ tests.
The mathematical argument does not rely on the correctness of any other
comparison or on its verdict.

## Definitions, vacuity, junk values, and traps

Definition body: PASS; the sum of the i-th coordinates of ∫f_i dD is
∫f·dD. Carrier/type: PASS; Euclidean R^d provides the finite-dimensional
norm and Borel structure. Representative independence: PASS; test fields
are actual continuous functions and vector measures agree on Borel sets.
Characterization: PASS; the smooth coordinate tests determine the entire
measure on Ω, and the outside condition removes the only invisible part.
Arbitrary choice: PASS; no witness is fixed by a junk-valued definition;
uniqueness eliminates dependence on the chosen extension.

The represented measure has finite variation because its mass equals
`ofReal ‖Λ‖`, a finite nonnegative number. The comparison measure has
explicit finite variation. Each component of every field is continuous
and bounded, so all displayed vector integrals are integrable, not zero
fallbacks. No differentiation or division occurs. `tsupport f ⊆ Ω` is
explicit for both the upper and lower test-space conditions: compact
support with restricted volume is not being substituted for C_c(Ω).

Satisfiability: take T to be the smooth compact fields in Ω and Λ=0.
For Ω nonempty and d>0, evaluation at an interior point paired with a
nonzero vector gives a nonzero functional and a vector Dirac measure.
For Ω empty, T={0}, Λ=0,D=0; for d=0 all vector fields and vector measures
are zero and the conclusion remains correct. Without the outside-mass
condition, a nonzero Dirac measure at a point of Ωᶜ would defeat uniqueness;
the actual statement correctly excludes it. The target is not weakened
to existence only: exact mass and full uniqueness are included. No claim
about (L∞)* or L¹ weak compactness is made. The hypotheses are readable
standard functional analysis.

## Mechanical evidence

`mfg.py coherence` ran against a verified-current export: 1153 notes,
zero problems, no statement warnings. Its global notice about 448 upstream
declarations without notes is a documentation backlog, not a hidden premise.
The local closure is just this theorem, with no argument-free Prop. The
current challenge receipt passes this target. Source and challenge signatures
and the relevant proof were inspected; no new build or replay is claimed.
No other system's comparison was read. Final form checked with
`mfg.py audit-form`.
