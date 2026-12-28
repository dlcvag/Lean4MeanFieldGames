# Fidelity comparison (codex)

## Source reconstruction, recorded before reading the statement or Lean

Checked `literature/books/foundations/Oksendal2003.pdf`, Chapter 2,
pp. 8–14, against bibliography key `MR2001996` (sixth edition; the local
PDF carries the Springer reprint copyright). Section 2.1 assumes a complete
probability space (Ω,F,P), Borel measurable random variables valued in R^n,
and time in [0,∞). Expectations mean genuinely integrable random variables.
Section 2.2 fixes an arbitrary deterministic x∈R^n. Brownian motion means
all finite-dimensional distributions (2.2.1)–(2.2.2), with heat kernel
covariance (t−s)I and the Dirac convention at zero elapsed time.
Continuity has not yet been assumed at the location of these claims.

Equation (2.2.9), p. 13: for arbitrary s,t≥0,
E^x[(B_t−x)·(B_s−x)]=n min(s,t) and E^x[|B_t−x|²]=nt.
Products are Euclidean inner products and squares are squared Euclidean
norms, as confirmed by the covariance blocks (2.2.7). All such products
are integrable. The result is a scalar trace of covariance, not the entire
matrix assertion. No ordering between s and t is required.

## Binders and expanded hypotheses

Rows shared by the targets are listed once; target-specific rows follow.
The fields below are the complete fields of the project-defined bundle
`IsPreBrownianMotion`, including the upstream law predicate it contains.

| Binder or hypothesis | Classification |
| --- | --- |
| Universe level of Ω | typing |
| Ω : Type | standing |
| MeasurableSpace Ω | standing |
| n : ℕ; EuclideanSpace ℝ (Fin n) | standing |
| B : NNReal → Ω → EuclideanSpace ℝ (Fin n) | source |
| x : EuclideanSpace ℝ (Fin n), deterministic starting point | source |
| P : Measure Ω, not separately assumed complete | ruled (plan.md section 14, general measure setting; proof sketch below) |
| hB : IsPreBrownianMotion B x P | source |
| hB.isPreBrownianReal_coord : ∀ i, IsPreBrownianReal (Bᵢ−xᵢ) P | source |
| Coordinate i : Fin n in isPreBrownianReal_coord | source |
| IsPreBrownianReal.hasLaw : finite-dimensional centered Brownian laws | source |
| I : Finset NNReal in hasLaw, universally quantified | source |
| HasLaw.aemeasurable for each finite restriction | ruled (plan.md section 14, general measure setting; AE representative argument below) |
| HasLaw.map_eq : pushforward equals projectiveFamily I | source |
| hB.iIndepFun_coord : independence of the coordinate random paths | source |
| Coordinate i : Fin n in iIndepFun_coord | source |
| Time r : NNReal in each coordinate random path | standing |
| Sample ω : Ω in random variables and integrals | standing |
| s : NNReal in product integrability and covariance targets | source |
| t : NNReal in all three targets | source |

## Meaning of the definitions and permitted generality

Inspected `lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean:39` and
`.lake/packages/mathlib/Mathlib/Probability/BrownianMotion/Basic.lean:75`.
The project bundle has exactly two fields: centered real Brownian laws in
each coordinate, and mutual independence of the coordinate paths. It has
no moment identity, conclusion of this note, or auxiliary unproved claim
as a field. In the upstream `HasLaw` both AE measurability and equality
of pushforward measures are required; a nonmeasurable-map zero fallback
cannot manufacture the law.

Definition body: PASS. For any finite collection of times, independent
coordinate Gaussian vectors have joint mean (x,…,x) and covariance
min(s,t)δᵢⱼ. Successive Gaussian increments therefore have product heat
kernel laws, including the Dirac law at time zero. Conversely the heat
kernel laws give independent coordinate cylinders; a monotone-class
argument gives independence for the product σ-algebras of coordinate
paths. This is equivalence with the source, not merely consistency.
Carrier/type: PASS. Finite-dimensional real Euclidean space has the
correct norm, inner product, Borel structure and completeness. The extra
n=0 case is the one-point vector space and is harmless.
Representative independence: PASS for these law/integral/independence
claims. At each finite selection of times, taking a union of finitely
many null exceptions preserves the joint law. A product-measurable path
event depends on at most countably many times, so this also handles the
coordinate-path independence field without asserting a common null set
for all uncountably many evaluations.
Characterization: PASS in the stated AE-measurable convention. On the
source's complete space this is ordinary measurability. On an incomplete
space it is the standard extension to AE-measurable random variables.
Arbitrary choice: PASS. These predicates do not choose a path, witness,
or fallback value. `projectiveFamily` is a centered multivariate Gaussian
with covariance min(s,t); this matrix is positive semidefinite because
it is the Gram matrix of 1_[0,t] in L². Thus no invalid-covariance fallback
is used (see `.lake/packages/mathlib/Mathlib/Probability/BrownianMotion/GaussianProjectiveFamily.lean:55`
and its definition at line 81).

Independent proof sketch for the section 14 generalization: all relevant
finite vectors have measurable representatives and the prescribed
Gaussian laws. Integrals, moments and finite independence are invariant
under AE equality, and can be calculated from those laws on any measure
space. For path independence use the countable-coordinate argument just
given. No completion assumption is used. This generality serves the
project's moment estimates and stochastic integration interface.

The apparent lack of an explicit probability-measure hypothesis is not a
hole, even for n=0: `iIndepFun_coord` includes independence for the empty
finite subfamily. Its empty intersection is Ω and its empty product is 1,
so P(Ω)=1. This follows by unfolding `iIndepFun`, `iIndep` and `iIndepSets`
in Mathlib's `Probability/Independence/Basic.lean` and
`Probability/Independence/Kernel/Indep.lean:68`. In particular the zero
measure and an empty probability space cannot satisfy hB.

Nonvacuity: on canonical n-dimensional Wiener space, let B_t=x+W_t
with independent real Wiener coordinates. This satisfies every field,
for arbitrary x and n>0. For n=0 use the unique vector-valued process on
a one-point probability space. These are mathematical witnesses; no new
Lean witness was compiled in this audit.

## Source against note; note against Lean

`Challenges/AnalysisBase/Stochastic/BrownianMotionMoments.lean:51`,
`:59` and `:66` respectively state product integrability, the scalar
inner-product covariance n min(s,t), and the squared-distance moment nt.
All match the Statement and the two identities of (2.2.9). The norm
is Euclidean and `inner ℝ` is the real dot product. The factors n and
t are coerced to ℝ; there is no natural-number subtraction or integer
normalization. Both times are arbitrary nonnegative reals, without an
unannounced order assumption. This is the scalar trace identity printed
in (2.2.9), not a claim that the full covariance matrix has been proved
by a scalar inner-product calculation.

Independent proof sketch: put U_tᵢ=B_tᵢ−xᵢ. The finite-dimensional
law gives E U_tᵢ=0, E(U_tᵢ)²=t and
E(U_tᵢ U_sᵢ)=min(s,t). Cauchy–Schwarz gives
E|U_tᵢ U_sᵢ|≤sqrt(ts)<∞. A finite sum is integrable, so its
integral is the sum of the coordinate products, n min(s,t). Taking s=t
and using the real inner-product norm identity gives nt. The same proof
works with AE-measurable coordinates on an incomplete space, as allowed
above. No moment bound or conclusion has been smuggled into hB.

Junk values and endpoints: genuine integrability is a separate target
and also follows from the hypotheses for each identity, so zero means
are not accidental Bochner fallbacks. At s=0 or t=0 the centered initial
value is zero almost surely. At s=t the product is the squared norm;
at n=0 it is the empty sum. All boundary cases agree with the source.
No existential witness or unspecified constant occurs; the answer is
exactly n min(s,t) or nt and is independent of x, Ω and the version.

Readability and weak-target check: “integrable Euclidean inner product”
is standard language and the exact printed formulas are targets. Finite
dimension avoids the vector-valued completeness trap. There is no
compact-support, L∞ duality, weak L¹ subsequence, derivative or division
issue. Zero scalar cross-covariance is not used to deduce independence
of vector variables in this note.

Verdict: PASS

The source, mathematical Statement and all three challenge signatures
agree, with genuine integrability and the correct Euclidean scalar
covariance, quantifiers and endpoint cases.

## Mechanical warnings and scope of verification

Ran `mfg.py coherence` read-only. It printed no statement-specific warning
for this note and no zero-argument Prop warning. It exited 1 for two
global issues: the built book edition and built status edition are out
of date. It also reported the existing aggregate of 430 upstream
statement declarations without notes. None is evidence that this target
assumes its conclusion. Direct inspection of the local definitions found
no hidden zero-argument proposition or arbitrary axiom.

The named target declarations are currently in the cited challenge,
with `sorry` proofs, and the proposed `lean/AnalysisBase/Stochastic/`
solution modules are absent in this checkout. The note correctly labels
them stated/queued. This verdict concerns statement fidelity, not a
claim of implementation, challenge discharge, or kernel verification.
No other system's comparison or audit fixture was read. Only the six
requested repository comparison files were written. Form checked with
`mfg.py audit-form`; no audit/approval record or git write was performed.
