# Fidelity comparison: Brownian-Motion-Mean

## Source premises (recorded first)

Source premises reconstructed before opening the note body, Lean or challenge: Øksendal, literature/books/foundations/Oksendal2003.pdf, section 2.2, pp. 12–14, Definition 2.2.1 and (2.2.2)–(2.2.8). On a probability space (Ω,F,P^x), for any fixed starting point x in R^n, all finite collections of times 0 ≤ t₁ ≤ … ≤ tₖ have the Gaussian transition law. Each time t ≥ 0 is universally quantified. The mean is x; specializing n=1 and x=0 gives mean zero. Finite Gaussian moments follow from the Gaussian density, including the degenerate time zero. Path continuity is not needed for this marginal assertion. Chapter 3 uses P=P^0 as a standing convention (p. 21).

## Verdict and comparison

Verdict: PASS

The note's mean identity is precisely (2.2.8), including arbitrary starting point, dimension and time. Its additional finite-moment and integrability targets are explicitly identified as consequences, not quotations of separate printed theorems. They prevent the mean identity from being vacuous. The pre-Brownian formulation retains the laws used in the proof and does not need continuity. This also agrees with the source's initial law-based Definition 2.2.1, before the continuous-version convention.

Checked `Challenges/AnalysisBase/Stochastic/BrownianMotionMoments.lean:29`, the following two targets, and `lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean:39`. The challenge has exactly the note's three conclusions: `MemLp (B t) p P`, `Integrable (B t) P`, and integral equal to `x`. The other covariance targets in that file are outside this audit. The finite exponent is an arbitrary nonnegative extended real different from infinity; the source's usual positive finite moments are all covered. At p=0, `MemLp` merely asserts almost-everywhere strong measurability, which the Gaussian laws supply; no positive-moment claim is inferred from that endpoint.

## Binder and hypothesis inventory

Rows for definition fields include their internal quantifiers. The three targets share the first rows; only `memLp_eval` has `p` and `hp`.

| Binder or hypothesis | Classification |
|---|---|
| `Ω : Type*`, universe level | typing |
| `[MeasurableSpace Ω]` | standing |
| `n : ℕ`, coordinate dimension, with the harmless zero-dimensional extension | ruled (plan.md section 14, finite-dimensional extension; proof below) |
| `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)` | source |
| `x : EuclideanSpace ℝ (Fin n)` | source |
| `P : Measure Ω` | source |
| `hB : IsPreBrownianMotion B x P` | source |
| `t : ℝ≥0`, arbitrary time including zero | source |
| `p : ℝ≥0∞`, auxiliary finite-moment exponent | ruled (plan.md section 7, auxiliary consequences; section 14, exponents; proof below) |
| `hp : p ≠ ∞` | ruled (plan.md section 14, endpoint exclusion; Gaussian counterexample below) |
| `hB.isPreBrownianReal_coord : ∀ i : Fin n, IsPreBrownianReal (B_i-x_i) P` | ruled (owner’s recorded decision in docs/STOCHASTIC_PLAN.md, ST1) |
| Each coordinate's upstream `IsPreBrownianReal.hasLaw`, for every finite time set `I` | source |
| Each `HasLaw.aemeasurable`, measurability of the finite-dimensional random variable up to null sets | standing |
| Each `HasLaw.map_eq`, its pushforward equals the Brownian Gaussian projective law | source |
| `hB.iIndepFun_coord`, independence of the coordinate random paths, for all finite coordinate subfamilies and measurable cylinder events | source |

## Definition checks

Body: PASS. Subtracting `x i` before applying the centered real Brownian predicate gives the correct starting law. Independence of unshifted coordinate paths is equivalent to independence after deterministic coordinate translations. Finite collections of coordinate evaluations then have the product of the scalar Gaussian finite-dimensional laws, which reconstructs the heat-kernel law (2.2.2).

Carrier/type: PASS. `EuclideanSpace ℝ (Fin n)` is finite-dimensional real Euclidean space, with its ordinary norm and complete/separable structure. No infinite-dimensional Gaussian integrability is presumed.

Representative independence: PASS for this theorem. The upstream laws use `HasLaw`, which includes a.e. measurability, so a nonmeasurable pushforward cannot silently become the zero measure. Fixed-time modifications on null sets preserve both the conclusions and finite-dimensional laws. Exact sample paths are not asserted to be continuous.

Characterization: PASS for the stated pre-Brownian convention, by the coordinate-law argument above and ST1. The source's continuous Brownian motions satisfy it. There is no hidden assumption of the desired mean or integrability in the project bundle.

Arbitrary choice: PASS. The structure imposes laws and independence; it selects no random variable or arbitrary zero fallback.

## Proof sketch, endpoints and non-vacuity

For each coordinate, `B_i(t)-x_i` has law N(0,t), by the singleton-time law. For t>0 every finite positive power of its absolute value is integrable against the Gaussian density; adding the constant x_i preserves this property, also for powers below one. At t=0 its law is a point mass. Finitely many coordinates imply the vector finite-moment assertion by equivalence of finite-dimensional norms (or bounding the norm's power by a finite sum of coordinate powers). Their first moments are x_i; coordinatewise Bochner integration gives x. Thus the vector integral is genuinely integrable before its value is computed.

`iIndepFun_coord` forces P to be a probability measure, including when n=0: the empty-family independence equation says P(Ω)=1. This was checked against Mathlib's `iIndepFun.isProbabilityMeasure` in `.lake/packages/mathlib/Mathlib/Probability/Independence/Basic.lean:789`. In dimension zero the vector space is a singleton, so integrability and the identity are harmless, not contradictory. In positive dimension, classical Wiener space with independent coordinates, translated by x, is a non-vacuous model. No formal existence proof is claimed here.

The excluded infinity endpoint really fails: for n=1, t=1, x=0, a standard normal has positive tail probability above every finite bound, so is not essentially bounded. At t=0 or dimension zero it can hold, but a theorem uniform in t and dimension cannot include infinity. The note records this exact reason. The conclusion introduces no constants or witnesses; the mean depends only on the already quantified x, not on t or a hidden choice.

## Readability and traps

The note and challenge are readable statements about Gaussian vectors. There are no derivatives, zero denominators, compact-support assertions, duality identifications, weak compactness claims or infinite-dimensional target issues. This is the full mean identity, not a weaker substitute; the two supporting targets strengthen its explicit integrability guarantees.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It reported two global problems: the built book edition and built status edition are out of date. It also reported 430 upstream declarations without notes. It printed no statement-specific warning, in particular no argument-free `Prop` warning for this target. Those book problems were not repaired, because this audit may change only its comparisons. Direct inspection of the definitions found no fixed proposition smuggled in as a hypothesis.

The named target declarations are currently in the indicated challenge, with `sorry`; no corresponding solution module exists under `lean/AnalysisBase/Stochastic` in this checkout. This is a fidelity verdict on the statements, not certification of implemented proofs. No build, audit recording, approval, or Git write was performed. No other comparison or seeded-test expectation was read.

The source was checked in the local registered PDF; `MR2001996` resolves to the sixth edition, 2003, in `bibliography/mfgv10_nn.bib`. Source premises above were written before opening the note body, challenge or specification. `mfg.py audit-form` was run on all four requested comparisons and accepted each form (PASS).
