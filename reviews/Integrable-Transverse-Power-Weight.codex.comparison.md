# Fidelity comparison: Integrable-Transverse-Power-Weight

## Premises recorded before project Lean

No printed source is cited (`sources: []`); this is a project lemma under
plan.md section 7. Before opening the note body or project Lean, I checked
.lake/packages/mathlib/Mathlib/Analysis/SpecialFunctions/JapaneseBracket.lean, `integrable_one_add_norm`:
for any finite-dimensional real normed vector space E with its Borel structure
and any additive Haar measure mu, and any real r with dim(E)<r,
x |-> (1+norm x)^(-r) is integrable. The intended transverse setting is
E=R^(d-1), Lebesgue measure, d>=1. Every positive surplus delta above the
transverse dimension gives integrability, including d=1 (the one-point R^0).
The task describes a surplus 1+delta; the upstream theorem already permits any
positive surplus. No assertion about a universal numerical integral bound or
about the critical exponent r=dim(E) follows.

The checkout has no `literature/` directory. There are no bibliography keys to
resolve for this note; no fidelity to a printed source is claimed or certified.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
| --- | --- |
| `d : ℕ` | ruled (plan.md section 7, project-lemma ruling) |
| `hd : 1 ≤ d`, the stated transverse-dimension convention | ruled (plan.md section 7, project-lemma ruling) |
| `δ : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hδ : 0 < δ` | ruled (plan.md section 7, project-lemma ruling) |
| Integrand variable `y : EuclideanSpace ℝ (Fin (d - 1))` | typing |
| Standard real Euclidean structure and Lebesgue `volume` | standing |

There is no project-defined bundle or structure in the signature. The standing
Euclidean and Lebesgue conventions agree with the upstream theorem's real
finite-dimensional normed-space and additive Haar-measure assumptions. The
condition hd is mathematically unnecessary if natural subtraction is read
literally at d=0, but it is the explicit project restriction making d-1 the
actual transverse dimension, rather than silently treating R^(-1) as R^0.

## Independent proof and comparison

Let n=d-1 and r=n+delta. Then r>n. The upstream theorem
`integrable_one_add_norm` specializes to E=R^n, mu=volume and this r, giving
exactly the displayed integrand. Independently, for n>0 it is continuous and
bounded on the unit ball; at radius rho>=1 it is bounded by rho^(-n-delta).
The radial tail is bounded by a constant times integral_1^infinity
rho^(-1-delta), which is finite because delta>0. For n=0 the space is a single
point with mass one and the function equals one. This proves the claimed
boundary case directly.

`lean/AnalysisBase/Lp/HyperplaneSplitting.lean:395` and
`Challenges/AnalysisBase/Lp/HyperplaneSplitting.lean:56` have the same
hypotheses and exponent `-((d - 1 : ℕ) : ℝ) - δ`. The note faithfully prints
that exponent. Despite the historical name ending `neg_sub_one`, no extra
minus one occurs. The original task's faster decay with surplus 1+delta is
covered by substituting that positive surplus; the note explicitly states
the stronger integrability assertion, with a proof. There is no false claim
of a printed theorem in a paper.

No constant or witness is quantified in the conclusion. “Uniform in d” means
the theorem applies in each finite dimension, not a dimension-independent
numerical upper bound on the integral. The note states no such upper bound.
The excluded critical surplus delta=0 diverges in positive transverse
dimension; d=1 happens to allow it too, but the stated positive-surplus family
serves the transverse application and does not pretend to characterize all
integrable exponents.

## Definitions and traps

Body: PASS, ordinary positive-base real power of 1+Euclidean norm.
Carrier/type: PASS, precisely R^(d-1), with natural subtraction harmless
under hd. Representative independence: PASS, pointwise Euclidean vectors,
not equivalence classes. Characterization: PASS, standard power decay with
integrability as conclusion. Choice dependence: PASS, no arbitrary witness
or zero fallback. The positive base excludes Real.rpow's nonpositive-base
conventions. `Integrable` asserts actual absolute integrability, so the
statement cannot pass by giving a divergent integral the value zero.

Nonvacuity: d=2, delta=1 gives (1+abs y)^(-2), whose integral is 2; d=1 gives
integral 1. No derivative, compact-support, scalar duality, vector-valued
regularity or weak L1 compactness claim is involved. The type and hypotheses
have direct standard mathematical readings, and the result is the announced
auxiliary integrability lemma.

## Mechanical checks and verdict

`mfg.py coherence` produced no warning for this note and no disguised-theorem
warning. Its global out-of-date-ledger failure is a record problem, not an
integrability hypothesis. No records were repaired. This audit does not claim
a fresh build or kernel replay.

Verdict: PASS — the precise exponent, measure, dimension-one case and positive-surplus hypotheses agree with the note and the upstream estimate.

Validation: `mfg.py audit-form` accepted this comparison. All audited target
signatures match their challenge signatures after whitespace normalization.
