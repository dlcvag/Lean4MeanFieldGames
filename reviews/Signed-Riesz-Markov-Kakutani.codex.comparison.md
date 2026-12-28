# Fidelity comparison: Signed-Riesz-Markov-Kakutani

## Source premises reconstructed before reading the note or Lean

Audit by codex, 5 December 2026. This section was written before opening either
requested note, its Lean implementation, or its challenge. No other comparison
was read.

Source: Gerald B. Folland, *Real Analysis*, second edition (1999), bibliography
key `FollandRealAnalysis`, local `literature/books/foundations/Folland1999.pdf`.
The accompanying text was read at chapter 7, sections 7.1 and 7.3, and the PDF
was visually checked at printed pages 222–223 (PDF pages 235–236).

Chapter 7's standing convention (printed p. 211) is that X is an arbitrary
locally compact Hausdorff space, with its Borel sigma algebra. No countability,
metrizability, nonemptiness, or compactness assumption is imposed in Theorem
7.17. A Radon positive measure is finite on compact sets, outer regular on
Borel sets, and inner regular on open sets (p. 212). A signed Radon measure
has Radon positive and negative Jordan variations (p. 222). Total variation
is the sum of those variations; integration against a finite signed measure
is the difference of the integrals against them (section 3.1, pp. 87–88).

Theorem 7.17 (p. 223) quantifies over every such X, every complex Radon measure
mu in M(X), and every f in C_0(X). It asserts that mu maps to the bounded
linear functional f maps to integral f dmu by an isometric isomorphism onto
C_0(X)*. The measure norm, explicitly defined on p. 222, is |mu|(X).
Thus for every bounded linear functional L there exists exactly one measure
mu representing L simultaneously for every f, and its total variation mass
is exactly the operator norm of L. The measure may depend on X and L, never
on the individual test function; no unspecified norm constant occurs.

Corollary 7.18 (p. 223) specializes to every compact Hausdorff X, where
C_0(X)=C(X). The real signed version follows from the real functional Jordan
decomposition in Lemma 7.15 and the discussion on pp. 221–222: represent the
two positive parts by finite Radon measures and take their difference.
Uniqueness follows by testing continuous functions (or by complexification
and Theorem 7.17). For the real norm equality, approximate the sign of the
signed measure by real continuous functions bounded by one in L1 of its
finite regular total variation. This gives the lower norm bound; the upper
bound is the integral triangle inequality. Real scalars and compact X are
specializations, not the full generality of the printed Theorem 7.17.

In particular the signed measure is finite, no positivity is required of L,
and regularity of the representing measure is essential to uniqueness.

## Verdict and source against note

Verdict: PASS

The statement faithfully gives the compact, real specialization of Folland
Theorem 7.17, with the compact case also printed as Corollary 7.18. The
Statement explicitly says compact Hausdorff and real; the Fidelity section
explicitly identifies the broader C_0(X) result and says that only the real
case is stated. This satisfies the restricted-statement ruling in plan.md
section 7. Compactness also matches the recorded decision R7 in
`pending_decisions.md` and stage 4a of `docs/DUAL_PAIR_PLAN.md`; the real
setting matches section 14. No restriction is concealed as the full locally
compact complex theorem. The source proof sketch above verifies the real
specialization independently.

The note keeps both existence and uniqueness, and makes uniqueness relative
to regular total variation explicit. Its signed integral, regularity, finite
mass, and absence of positivity of the functional all match the source.
Separating the norm identity into the companion theorem loses no content
from this note's stated representation claim.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
| --- | --- |
| Universe level and `{K : Type*}`, the arbitrary underlying set | typing |
| `[TopologicalSpace K]`, the topology on the source space | source |
| `[T2Space K]`, Hausdorff separation | source |
| `[CompactSpace K]`, compact rather than merely locally compact | ruled (pending_decisions.md, R7; plan.md section 7, Restricted statements and project lemmas; also explicitly Folland Corollary 7.18) |
| `[MeasurableSpace K]`, the measurable-space structure used to type measures | typing |
| `[BorelSpace K]`, including its `measurable_eq` field identifying that structure with the Borel sigma algebra | standing |
| Real scalar field in the functional and test functions | ruled (plan.md section 14, Target spaces: real scalars come first; plan.md section 7, Restricted statements and project lemmas) |
| `(ℓ : StrongDual ℝ C(K, ℝ))`, universally quantified bounded linear functional | source |
| Bundled functional's underlying map `C(K, ℝ) → ℝ` | source |
| Bundled functional's additivity law, for every pair of functions | source |
| Bundled functional's homogeneity law, for every real scalar and function | source |
| Bundled functional's continuity law, equivalent here to boundedness for the uniform norm | source |
| Existential unique `(ν : SignedMeasure K)`, a single measure for the whole functional | source |
| Conclusion `ν.totalVariation.Regular`, regularity of that witness | source |
| Signed measure's `measureOf' : Set K → ℝ`, finite real values on Borel sets | source |
| Signed measure's `empty'`, value zero on the empty set | standing |
| Signed measure's `not_measurable'`, fixed zero extension to non-Borel sets | typing |
| Signed measure's `m_iUnion'`, countable additivity for every pairwise disjoint sequence of Borel sets | standing |
| Regularity's inherited finiteness field: every compact set has finite variation mass | source |
| Regularity's inherited `outerRegular` field: for every Borel A and r greater than its mass, an open U containing A has mass less than r | source |
| Regularity's `innerRegular` field: for every open U and r below its mass, there is a compact subset with mass greater than r | source |
| Jordan decomposition's `posPart`, the positive measure | standing |
| Jordan decomposition's `negPart`, the negative measure | standing |
| Jordan decomposition's `posPart_finite`, finite positive variation | source |
| Jordan decomposition's `negPart_finite`, finite negative variation | source |
| Jordan decomposition's `mutuallySingular`, the two parts are mutually singular | standing |
| Each test `(u : C(K, ℝ))`, universally quantified in the representation identity | source |
| Test function's bundled map `K → ℝ` | source |
| Test function's bundled continuity proof | source |
| `(x : K)` bound by the integral | typing |
| Conclusion `ℓ u = ∫ᵛ x, u x ∂•ν` for all test functions | source |
| The competing signed measure μ implicit in `∃!` | source |
| The competing μ's regularity and representation hypotheses, implying μ = ν | source |

## Note against challenge and implementation; witness dependence

The declarations at lines 22–26 of the challenge and 393–397 of
`lean/AnalysisBase/FunctionalAnalysis/SignedRieszMarkovKakutani.lean`
have the same binder list and proposition. In particular the scope is
`∀ ℓ, ∃! ν, Regular |ν| ∧ ∀ u, representation`, not `∀ u, ∃ ν`.
The uniqueness quantifier ranges over all signed measures satisfying both
conjuncts; there is no unjustified uniqueness among nonregular measures.
The generated declaration in the note agrees with the actual source files.

The witness can depend on K, its topology/Borel structure, and ℓ, but not on
u. Uniqueness removes dependence on positive-functional decompositions or
Hahn–Banach choices used in construction. There is no free constant or
hidden dependence on a bound supplied by the user. This is exactly the
source's inverse correspondence. No input bundle already asserts the
conclusion.

A direct proof sketch confirms substance: decompose ℓ into two positive
functionals on the lattice C(K,ℝ); positive RMK gives finite regular measures
for each. Their difference represents ℓ. Its total variation is dominated
by the sum and is regular. For uniqueness, subtract two regular representing
measures; their difference is still regular and represents zero, so the
norm identity makes its variation mass zero and hence the measures equal.
There is no circular assumption: the norm theorem is proved separately for
arbitrary representing pairs without invoking representation existence.

The target is the full claimed existence-and-uniqueness theorem, not an
auxiliary positivity result. Together with the norm theorem and linearity
of integration it gives the announced real isometric dual identification.
All hypotheses have their usual mathematical meaning and serve the compact
C(K)/measure duality application recorded in the plan.

There are no project-defined structures, predicates, or bundles in either target
signature. Both files import only Mathlib. The table expands the material
upstream bundles as well, including the regularity and Jordan fields; the
Jordan fields are properties of the canonical decomposition, not extra
assumptions about an input measure. None hides a representation or norm
identity. All remaining algebraic instances are the standard structures on
real numbers and continuous functions, not independent hypotheses.

## Definitions and default values

These are theorem audits, not audits of a newly declared definition. The
meaning-bearing upstream definitions were nevertheless checked separately:

- **Bodies: PASS.** `StrongDual ℝ C(K, ℝ)` abbreviates `C(K, ℝ) →L[ℝ] ℝ`
  (`Topology/Algebra/Module/ContinuousLinearMap/Basic.lean`, lines 93–98).
  `SignedMeasure K` abbreviates `VectorMeasure K ℝ`
  (`MeasureTheory/VectorMeasure/Defs.lean`, lines 50–66), with countable
  additivity, zero on the empty set, and a fixed zero extension off the
  measurable sets. `SignedMeasure.totalVariation` is the sum of the two
  Jordan measures (`VectorMeasure/Decomposition/Jordan.lean`, lines 459–464).
  `Measure.Regular` extends finiteness on compact sets and outer regularity,
  adding inner approximation of open sets by compact sets
  (`MeasureTheory/Measure/Regular.lean`, lines 304–318).
- **Carriers/types: PASS.** The function space consists of actual continuous
  real functions, with its supremum norm on compact K. The dual consists of
  continuous real linear functionals with the operator norm. A real-valued
  countably additive signed measure has finite Jordan parts, hence finite
  total variation; the instance immediately after `totalVariation` supplies
  exactly this fact. It is not an arbitrary vector measure of potentially
  infinite variation, nor an extended-real signed measure allowed an infinite
  mass.
- **Independence of representatives: PASS.** No quotient of continuous
  functions is used. Signed measure equality is equality on Borel sets;
  `VectorMeasure.ext_iff` shows that the zero extension off the sigma algebra
  does not add mathematical information. The integral is invariant under
  equality almost everywhere for the total variation. Different Hahn sets
  produce the same positive and negative measures.
- **Characterization: PASS.** The definitions describe precisely finite
  signed Borel measures and their Jordan total variation. Folland's signed
  Radon condition is equivalent to regularity of total variation here:
  finite sums of regular measures are regular, while each Jordan part is
  dominated by the regular sum and inherits regular approximation. On compact
  Hausdorff K, finite Radon regularity also gives inner compact approximation
  of every Borel set, by outer approximation of its complement. Thus the
  regularity condition is not merely a compatible but weaker property.
- **Arbitrary choice: PASS.** `toJordanDecomposition` does use
  `exists_compl_positive_negative.choose` (Jordan.lean, lines 200–202).
  Its inverse identities and `toJordanDecompositionEquiv` establish uniqueness
  of the resulting pair of measures. This choice does not change the total
  variation, represented functional, or the norm. Noncomputability of the
  integral likewise does not make its value arbitrary on integrable functions.

**Integral fallback.** In `VectorMeasure/Integral.lean`, lines 229–252,
`ν.Integrable f` means ordinary integrability against `ν.variation`, and
`∫ᵛ x, f x ∂•ν` uses real scalar multiplication as its bilinear pairing.
The definition can give zero for a nonintegrable function or incomplete
codomain. Neither case occurs here: the codomain is the complete space ℝ;
a continuous real function on compact K is Borel measurable, strongly
measurable (ℝ is second countable), and bounded; and `ν.variation` is finite
because `SignedMeasure.totalVariation_eq_variation` identifies it with the
finite Jordan total variation. Hence its norm integral is finite. This
argument holds for every candidate ν, not just for the eventual witness.
The implementation also proves this integrability explicitly where needed.
`integral_sub_vectorMeasure` and `integral_toSignedMeasure`, applied to the
Jordan decomposition, identify this integral with the ordinary difference
of the positive and negative integrals. The apparent flip of scalar
multiplication has no effect for ℝ.

**Mass fallback.** `ν.totalVariation.real Set.univ` is
`(ν.totalVariation Set.univ).toReal`. Although `ENNReal.toReal` maps infinity
to zero, total variation is finite here, so it denotes exactly the finite
nonnegative real mass. No division, derivative, or supremum of an unbounded
family is being used outside its valid domain.

## Vacuity, boundaries, and known traps

The hypotheses are satisfiable. On the one-point compact Hausdorff Borel
space, for any real a, evaluation `ℓ(u)=a*u(*)` is bounded and represented by
a times the Dirac measure; the mass and operator norm are both |a|. Taking
a negative verifies that positivity has not slipped into the hypotheses.
On a two-point discrete compact space the difference of its two Dirac
measures gives `ℓ(u)=u(0)-u(1)`, with norm and total variation both 2 despite
signed mass 0. This distinguishes total variation from net mass. The zero
functional and zero measure work on any K. The empty space is permitted:
its function space and dual are zero spaces and its only signed measure
is zero. Thus no hidden nonemptiness assumption is needed. These are
mathematical witness checks, not newly compiled Lean tests.

Regularity is substantive. Folland section 7.2, Exercise 15 (pp. 220–221),
gives on `[0,ω₁]` a nonregular Borel probability measure on the countable
ordinals whose integrals on continuous functions agree with the Dirac
mass at ω₁. Without regularity, representation would not be unique and
the difference of the measures would represent zero with total variation
mass 2. Both targets retain the condition excluding this counterexample.

The restricted-volume compact-support trap does not arise: K itself is
compact, with no open subdomain or restricted-volume interpretation. This
is the scalar dual of C(K), not a claim that `(L∞)*=L1`. The codomain is ℝ,
so no missing vector-valued completeness or geometric hypothesis occurs.
No weak subsequence is extracted from an L1 bound. There are no exponent
endpoints, boundary conditions, or differentiability hypotheses to lose.

## Mechanical checks and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning
for either audited statement, and in particular no nullary Prop warning.
Direct signature inspection also finds no local Prop abbreviation or assumed
unproved theorem. The command exited 1 solely because the built book and
status editions are out of date. Its other warnings concerned open tasks
for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth,
GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, and GPSM16-Lemma-Parameters;
it additionally reported the global backlog of 423 upstream declarations
without notes. None is a hypothesis or fidelity defect of these statements.
No generated file was rewritten.

Folland is the canonical bibliography source in both notes, and its local
edition, statement, standing conventions, and formulas were checked. The
representation note also mentions Rudin Theorem 6.19. No local Rudin volume
was found; that supplementary attribution is not independently certified
here and is not used to justify the verdict. Folland alone supplies the
complete mathematical comparison. No source misprint was found in the
passages used to reconstruct the statements.

No other system's comparison or seeded-test fixture was read. No build,
audit recording, approval, review command, or Git write was performed.
