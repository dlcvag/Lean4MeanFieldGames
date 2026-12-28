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

Equation (2.2.11), p. 14: for every finite strictly increasing
sequence 0≤t₁<⋯<t_k, the entire family B_t₁,
B_t₂−B_t₁,…,B_t_k−B_t_(k−1) is mutually independent, not merely
pairwise independent. In particular disjoint successive increments are
independent. Equal consecutive times may be admitted because their
increments are deterministic zero. The first value in the printed list
must also be accounted for. Gaussian joint laws and the covariance matrix,
not scalar zero covariance alone, justify this result.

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
| k : ℕ in iIndepFun_eval_increments | source |
| t : Fin (k+1) → NNReal in iIndepFun_eval_increments | source |
| ht : Monotone t | ruled (plan.md section 14, general probability setting; repeated-time proof below) |
| Universally quantified length in HasIndepIncrements | source |
| Universally quantified finite time sequence in HasIndepIncrements | source |
| Monotonicity hypothesis inside HasIndepIncrements | ruled (plan.md section 14, repeated-time proof below) |
| i : Fin k in the increments-only conclusion | source |
| i : Fin (k+1) in the conclusion with the starting value | source |
| Finite subfamilies and measurable test sets in iIndepFun | standing |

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

`Challenges/AnalysisBase/Stochastic/BrownianMotionGaussian.lean:59`
states `HasIndepIncrements B P`. Unfolding Mathlib's
`Probability/Independence/Process/HasIndepIncrements/Basic.lean:57`
gives, for every k and monotone t : Fin(k+1)→NNReal, mutual independence
of B_(t(i+1))−B_(t i), i∈Fin k. This is item 1 of the note.
The target at `:67` is the whole family in (2.2.11), including B_(t 0)
as member zero, as required by item 2. Thus the first target alone would
be weaker than the source, but the requested pair includes its full claim.
`iIndepFun` requires all finite intersections to factor, not merely
pairwise independence. The members are full Euclidean random vectors.

The Fin subtraction is checked rather than interpreted as Nat notation:
for i≠0 in Fin(k+1), i−1 is its ordinary predecessor. For i=0 the if
selects B_(t 0), so wrapping subtraction is never used in that member.
At k=0 the second target is a singleton family and the first an empty
family, both valid under the probability measure already forced by hB.

Independent proof: the joint vector of all time/coordinate evaluations
is Gaussian. For disjoint ordered intervals [r,s], [u,v], s≤u, each
cross-coordinate covariance is
δᵢⱼ[min(s,v)−min(s,u)−min(r,v)+min(r,u)]=0.
The entire cross-covariance block is zero, so the Gaussian characteristic
function factors across the increment vectors. This proves mutual
independence. Covariance between B_(t 0) and each later increment is also
zero, since min(t₀,tᵢ)−min(t₀,tᵢ₋₁)=0. Its deterministic mean x
does not change independence. Equivalently insert time 0 and replace
B_(t 0)−B_0 by B_(t 0)−x almost surely, then translate by x.

The section 14 extension from strict to nondecreasing times is justified
by deleting repeated times, using the strict-time statement, and
reinserting deterministic zero increments. Constants are independent of
all families on a probability space. This strengthens the source without
excluding any of its cases and serves Mathlib's process interface.

No integral or division appears in either target. Gaussian moments in
the proof sketch are finite, so an unintegrable “zero covariance” cannot
be used. A zero expected inner product alone would not prove independence
of Gaussian vectors: the proof uses every cross-coordinate covariance.
This is the relevant vector-valued trap here, and the premise really
provides the requisite joint Gaussian law. The other known L∞-duality,
compact-support and weak-L¹-subsequence traps do not occur.
There is no existential witness or unspecified constant. The same
independence assertion holds for every permitted sequence, with no
choice of sequence allowed to depend on ω.

Verdict: PASS

Both the increments-only interface and the full source family including
the first value are stated, with mutual vector independence and correctly
handled repeated times and finite-index subtraction.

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
