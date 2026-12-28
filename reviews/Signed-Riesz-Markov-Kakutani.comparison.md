# Fidelity comparison: Signed-Riesz-Markov-Kakutani

Auditor: codex. Date: 2026-12-03.

## Source reconstruction (written before opening the note body, Lean, or challenge)

Source: Folland, *Real Analysis: Modern Techniques and Their Applications*,
second edition (1999), bibliography key `FollandRealAnalysis`. Checked the local
`literature/books/foundations/Folland1999.txt` and PDF in the main checkout
(``); the worktree has no
`literature/` directory. Theorem 7.17 and Corollary 7.18 are on printed p. 223
(PDF page 236), visually checked. Chapter 7's standing conventions are on
p. 211, the Radon definition on p. 212, and the signed/complex measure definitions
and Proposition 7.16 on p. 222.

Premises and quantifier order, independently reconstructed from the source:

1. For every locally compact Hausdorff space X, use its Borel sigma algebra.
   C_0(X) consists of continuous functions vanishing at infinity, with the
   uniform norm. In the compact Hausdorff case of Corollary 7.18, C_0(X)=C(X).
   Neither metrizability, second countability, nor nonemptiness is assumed.
2. M(X) denotes complex Radon measures with norm |mu|(X). A positive Radon
   measure is finite on compact sets, outer regular on Borel sets, and inner
   regular on open sets. A signed Radon measure has Radon positive and negative
   variations. Proposition 7.16 equivalently characterizes the complex Radon
   condition by regularity of total variation. For finite measures these
   regularity conventions agree with compact inner approximation on Borel sets.
3. For every mu in M(X), define I_mu(f)=integral f dmu for every f in C_0(X).
   Theorem 7.17 says this map is a linear isometric bijection onto C_0(X)*.
   Thus for every bounded linear functional L there exists exactly one mu,
   chosen for that L and X, which represents L simultaneously for all f.
   Its total variation mass equals the operator norm of L. Conversely every
   such mu defines a bounded functional with precisely that norm.
4. Folland states the final theorem over complex scalars, but develops the real
   case explicitly through Lemma 7.15 and signed measures on pp. 221-222
   (also Exercise 16, p. 224). The real signed version has the same quantifier
   order: every real continuous linear functional on C(X,R) has a unique finite
   signed Radon representing measure and the same norm identity. There is no
   positivity assumption on L and no hypothesis supplying a representing measure.
5. The measure depends only on L and the underlying topological space, not on
   the test function. There are no free estimate constants: the norm identity
   has coefficient exactly one. All test functions are integrable because they
   are bounded and the total variation measure is finite.

## Source against note

The main citation resolves to the checked 1999 second edition. The note cites
Theorem 7.17; Corollary 7.18 on the same page explicitly supplies its compact
Hausdorff specialization. The source uses complex scalars in its final statement;
the note explicitly limits itself to real scalars and signed measures, in line
with the real case developed immediately beforehand and `plan.md` section 14
("Real scalars come first"). This is a declared specialization, not a claim to
have formalized all of the locally compact complex theorem. Compact-only scope
also has a recorded owner decision in `docs/DUAL_PAIR_PLAN.md`, "Decisions for
the owner", dated 2 December 2026. No extra metric, separability, nonemptiness,
or positivity restriction has appeared.

Independent justification of the real specialization: complexify a real bounded
functional L by L_C(f+ig)=L(f)+iL(g). This is bounded. In fact its norm is exactly
that of L: for any complex test function h, multiply by a unit complex number so
that L_C(h) becomes nonnegative real; its value is then L of the real part of the
rotated h, whose uniform norm is at most that of h. The reverse norm inequality
comes from real test functions. The unique complex representing measure is equal
to its conjugate, since L_C respects conjugation and uniqueness in Theorem 7.17
applies. Thus it is real signed. Conversely any signed representing measure
represents the complexification, proving uniqueness and the norm equality.
On compact K, C_0(K)=C(K), and Radon total variation is finite. This proves the
precise specialization without imposing any additional hypothesis.

The note's regularity convention matches Folland p. 212 and Mathlib's
`Measure.Regular` literally: compact finiteness, outer regularity on Borel sets,
and compact inner approximation of open sets. For a finite measure on a compact
Hausdorff space it also yields compact inner approximation of every Borel set:
outer-approximate its complement by an open set and take the closed, hence
compact, complement. Signed Radon regularity agrees with regularity of total
variation: the Jordan parts are dominated by their finite sum, and regularity
passes to a dominated finite Borel measure by the same approximation argument;
the converse follows by adding approximations. This is also the real case of
Folland's Proposition 7.16.

The representation note additionally mentions Rudin, *Real and Complex Analysis*,
Theorem 6.19. No copy of that book was found in the local literature inventory;
that secondary attribution is not independently verified here. The registered
Folland source fully supports the audited statements.

## Note against Lean and binder classification

Production: `lean/AnalysisBase/FunctionalAnalysis/SignedRieszMarkovKakutani.lean:393`.
Independent target: `Challenges/AnalysisBase/FunctionalAnalysis/SignedRieszMarkovKakutani.lean:22`.
Both state, verbatim up to formatting,

```lean
{K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
[MeasurableSpace K] [BorelSpace K] (ℓ : StrongDual ℝ C(K, ℝ)) :
  ∃! ν : SignedMeasure K, ν.totalVariation.Regular ∧
    ∀ u : C(K, ℝ), ℓ u = ∫ᵛ x, u x ∂•ν
```

The existential precedes the universal test-function binder. `∃!` applies to
the conjunction of regularity and representation, so uniqueness is exactly
among regular signed measures, not among all Borel signed measures. The note's
generated signature and prose agree. The norm identity is deliberately the
companion theorem, not an unstated hypothesis of this existence theorem.

| Binder or hypothesis | Classification | Evidence / meaning |
| --- | --- | --- |
| Universe level of `K : Type*` | typing | Lean's universe bookkeeping, with no mathematical restriction. |
| `K` | source | Arbitrary underlying space in Folland 7.18. |
| `[TopologicalSpace K]` | source | The topology on the source's compact Hausdorff space. |
| `[T2Space K]` | source | Hausdorff separation, explicitly in 7.18. |
| `[CompactSpace K]` | source | Compactness, explicitly in 7.18; also the recorded compact-only decision in `docs/DUAL_PAIR_PLAN.md`. |
| `[MeasurableSpace K]` | typing | Supplies the sigma-algebra slot; the following equality fixes it completely. |
| `[BorelSpace K]`, including `measurable_eq` | standing | Chapter 7, p. 211: measurable sets are exactly the Borel sets, not an arbitrary larger sigma algebra. |
| Real scalar/target type `ℝ` | ruled | Real-first specialization under `plan.md` section 14; independent complexification proof above. |
| `ℓ : StrongDual ℝ C(K, ℝ)` | source | An arbitrary bounded real linear functional, as in the real discussion preceding 7.17. |
| Underlying function of `ℓ` | source | Acts on all continuous real test functions. |
| Additivity field of the linear map underlying `ℓ` | source | Source linearity. |
| Scalar-compatibility field of that linear map | source | Source real linearity. |
| Continuity field of `ℓ` | source | Membership in the continuous dual, equivalently boundedness for the uniform norm. |
| `ν : SignedMeasure K` under `∃!` | source | Unique finite signed representing measure in the real form of 7.18. |
| `ν.totalVariation.Regular` in the conclusion | source | Source Radon condition, characterized by total variation regularity. |
| `∀ u, ℓ u = ∫ᵛ x, u x ∂•ν` in the conclusion | source | Represents the functional on every test function. |
| Competitor `μ : SignedMeasure K` in the expansion of `∃!` | source | Arbitrary competing representing measure. |
| Competitor regularity and representation assumptions | source | The competing measure belongs to the same Radon class and represents the same functional. |
| `ν.measureOf' : Set K → ℝ` | source | Real-valued finite signed Borel set function. |
| `ν.empty'` | source | The empty set has measure zero. |
| `ν.not_measurable'` | typing | The upstream total function is assigned zero off the Borel sigma algebra; no source assertion about such sets is required. |
| `ν.m_iUnion'` | source | For every disjoint sequence of measurable sets, the series of their signed masses converges to the mass of their union. |
| Regularity: inherited `IsFiniteMeasureOnCompacts` field | source | Total variation is finite on each compact set; here total finiteness already implies it. |
| Regularity: inherited `OuterRegular.outerRegular` field | source | For every Borel A and every r greater than its mass, an open superset has mass less than r. |
| Regularity: `innerRegular` field | source | Every open U is approximated from within by compact sets, in mass. |
| Jordan `posPart : Measure K` | source | Positive variation of the signed measure, Folland p. 222. |
| Jordan `negPart : Measure K` | source | Negative variation. |
| Jordan `posPart_finite` | source | Positive variation is finite in the compact Radon case. |
| Jordan `negPart_finite` | source | Negative variation is finite in the compact Radon case. |
| Jordan `mutuallySingular` | source | Jordan positive and negative variations have disjoint measurable supports. |
| Test function `u : C(K, ℝ)` | source | Universally quantified continuous real function; the same measure works for all u. |
| `u.toFun : K → ℝ` | source | Source test function on all of K. |
| `u.continuous_toFun` | source | Source continuity; compactness supplies boundedness. |
| Integral variable `x : K` | typing | Bound integration variable, not an additional point chosen in K. |

## Definitions, choices, and junk-value checks

There are no project-defined structures or predicate bundles in either target's
type. Both files import only Mathlib. The table also opens the relevant upstream
bundles to make their mathematical content explicit. Jordan fields listed there
are supplied by Mathlib's decomposition theorem, not additional caller hypotheses.

Although these are theorem audits, the definitions used by them were checked
separately on the five requested axes:

- **Body: PASS.** `SignedMeasure K` is `VectorMeasure K ℝ` with countable
  additivity. `totalVariation` is the sum of its Jordan positive and negative
  measures, not the absolute value of its total mass. `∫ᵛ x, u x ∂•ν` uses
  ordinary real multiplication as its bilinear pairing. `Measure.real univ`
  is `(ν.totalVariation univ).toReal`. The norm on `C(K, ℝ)` is the uniform
  norm, and the norm on `StrongDual` is the operator norm.
- **Carrier/type: PASS.** Measures live on the exact Borel sigma algebra;
  functionals are real continuous linear maps. Real-valued countably additive
  signed measures have finite total variation. This is implemented by the
  `IsFiniteMeasure s.totalVariation` instance, so no hidden bounded-variation
  hypothesis is omitted. Mathlib's `Regular` fields agree with the source.
- **Independence of representatives: PASS.** The input functions are actual
  continuous functions, not arbitrary representatives of an Lp class. The
  signed set function's forced zero outside measurable sets is an encoding
  convention and does not change its Borel restriction or integral. It also
  prevents spurious nonuniqueness from choices on nonmeasurable sets.
- **Characterization: PASS.** Every ordinary finite signed Borel measure
  extends to this bundled type by setting its values on nonmeasurable sets to
  zero, and every member restricts to such a measure. The regularity test has
  the source's precise approximation properties. The integral agrees with the
  difference of the two Bochner integrals against the Jordan parts: use
  `toSignedMeasure_toJordanDecomposition`, subtraction of integrals, and
  `integral_toSignedMeasure`. All involved functions are integrable.
- **Arbitrary choices: PASS.** The inspected upstream definition
  `SignedMeasure.toJordanDecomposition` does use `choose` on a Hahn
  decomposition. This is harmless, not concealed: the resulting pair is unique
  (`toJordanDecomposition_toSignedMeasure` and `toJordanDecomposition_eq`).
  Hence total variation and the integral are independent of that choice. The
  proof's positive decomposition and approximating functions are internal
  witnesses; they cannot affect the public unique measure or norm.

Specific upstream evidence at the pinned checkout:
`Mathlib/MeasureTheory/VectorMeasure/Defs.lean:49-64` defines the signed bundle;
`VectorMeasure/Decomposition/Jordan.lean:59-65,200-209,454-465` gives the
Jordan fields, choice, uniqueness, total variation and finiteness;
`VectorMeasure/Variation/SignedMeasure.lean:64` identifies total variation with
vector-measure variation; `Measure/Regular.lean:308-318` gives regularity;
`VectorMeasure/Integral.lean:231-252,363,671` gives integrability, the integral
and its zero fallback, and compatibility with positive-measure integration;
`Topology/ContinuousMap/Compact.lean:229-233` identifies the uniform norm.
Paths in this paragraph are relative to `.lake/packages/mathlib/`.

The integral does have a zero fallback for a nonintegrable function or an
incomplete target. Neither can occur here. The target is the complete space ℝ;
for every u in C(K,ℝ), u is Borel measurable and bounded, and
`ν.variation = ν.totalVariation` is finite. Thus the integral of |u| is finite.
This also explains why the Lean proof can use
`u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)`.
Support is taken on all of K, so this is not the trap involving compact support
relative to a restricted measure on an open domain. Finally, total variation
of `univ` is finite, so `ENNReal.toReal` cannot turn infinity into zero.
There is no derivative, denominator, or undefined extremum in the targets.


## Dependence, vacuity, strength, and adversarial checks

The only output witness is ν, depending on K (with its fixed structures) and ℓ.
It cannot depend on u. A competitor μ in the expansion of `∃!` must satisfy
both regularity and representation; uniqueness is equality of measures, not
merely equality of their integrals. No estimate constant is existentially
chosen. Internal Hahn–Banach decompositions do not appear in the statement.

The hypotheses are satisfiable and the conclusion is substantive. On the
one-point compact discrete space, ℓ(u)=a u(*) is represented by a times the
Dirac measure, for any real a, including negative a. On the empty space,
C(K,ℝ) is the zero space, ℓ=0, and the only signed measure is zero; `∃!` remains
true without assuming `Nonempty K`. Taking K to be two discrete points tests
signed cancellation: δ₀−δ₁ represents u↦u(0)−u(1), not the zero functional.
These are mathematical witnesses/checks, not newly compiled Lean tests.

Regularity is not an unnecessary narrowing of uniqueness: the source's
measures are Radon, and removing it on a general nonmetrizable compact space
would admit distinct Borel measures with identical continuous-function
integrals (the phenomenon in Folland Exercise 15). There is no hidden metric
hypothesis that would trivialize this issue. All hypotheses are readable as
standard topology, measure theory, and continuous linear duality.

This is the full unique-representation part of the requested compact real
RMK theorem. Together with the separately audited norm theorem it supplies
surjectivity, uniqueness, and isometry; linearity of the correspondence follows
from linearity of integration and uniqueness. Although no bundled linear
isometric equivalence is exported by this target, its stated mathematical
content is not replaced by a helper lemma. No claim about the dual of L∞, weak
sequential compactness of L¹, or unrestricted vector-valued representation is
made. The real scalar target has the required completeness.

Verdict: PASS

The source's explicitly scoped compact real representation theorem, the note,
and the independent Lean target agree. All hypotheses are source assumptions,
source conventions, typing data, or the justified real-scalar ruling; none is
excess. Regularity, finiteness, global test-function quantification, and
uniqueness have their intended meanings. This is a mathematical fidelity pass
with the mechanical coherence limitation recorded below.

## Mechanical warnings and verification boundary

Attempted `python3 tools/mfg.py coherence` without `--write`. It stopped before
checking declarations with `PermissionError: [Errno 1] Operation not permitted`
while opening `~/WorkLocal/lean4mfg/memory.lock`. Consequently it
produced no statement-specific warning list; this comparison does **not** claim
a successful mechanical coherence run. The required lock was not bypassed.

Manual replacement for the relevant warning check: the displayed target types
and challenge types refer only to standard Mathlib objects, with no
project-defined `Prop` constant, hidden assumption structure, or imported
project specification. The local proof helpers do not introduce an assumed
nullary proposition either. `ν.totalVariation.Regular` is an ordinary predicate
with a measure argument, whose three substantive fields were expanded above;
it is not an unproved theorem in disguise. No such fault was found by inspection.

The production and independent challenge signatures were compared directly,
including the explicit measure type and every typeclass, binder, quantifier,
and conjunction. The challenge imports only Mathlib and has `sorry` solely
in its target proofs. No recompilation or kernel-check claim is made by this
fidelity review. `python3 tools/mfg.py preflight` passed. No other auditor's
comparison or seeded-test fixture was read, and no audit record was created.
