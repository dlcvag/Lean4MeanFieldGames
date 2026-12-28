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

Theorem 2.2.3, p. 14: for every T>0 there exist α>0, β>0,
D>0, possibly depending on T and on the process, such that for every
s,t∈[0,T], E[|X_t−X_s|^α]≤D|t−s|^(1+β). Each X_t is measurable.
There exists a process Y on the same probability space with continuous
paths and, for every fixed t, P(Y_t=X_t)=1. Definition 2.2.2 puts the
universal time quantifier outside this probability-one assertion: it does
not require indistinguishability from X. The witness Y may depend on X
and its moment estimates; no Hölder conclusion is printed here.

## Binders and expanded hypotheses

This table covers both targets; n and the Euclidean codomain apply only
to the vector target. The real target is the separately stated n=1 case.
Neither target uses a project-defined hypothesis bundle.

| Binder or hypothesis | Classification |
| --- | --- |
| Universe level of Ω | typing |
| Ω : Type | standing |
| mΩ : MeasurableSpace Ω | standing |
| P : Measure Ω without a completion requirement | ruled (plan.md section 14, general measures; construction below) |
| IsProbabilityMeasure P, including measure_univ = 1 | standing |
| n : ℕ in exists_continuous_version | standing |
| X : NNReal → Ω → ℝ, real target | source |
| X : NNReal → Ω → EuclideanSpace ℝ (Fin n), vector target | source |
| hXm : ∀ t, Measurable (X t) | standing |
| t : NNReal in hXm | standing |
| hX : local moment condition | source |
| T : NNReal, universally quantified in hX | source |
| 0 < T in hX | source |
| α : ℝ, existentially quantified after T | source |
| β : ℝ, existentially quantified after T | source |
| D : ℝ, existentially quantified after T | source |
| 0 < α | source |
| 0 < β | source |
| 0 < D | source |
| s : NNReal in moment bound | source |
| t : NNReal in moment bound | source |
| s ≤ T | source |
| t ≤ T | source |
| Lower integral moment inequality | source |
| ω : Ω under the lower integral | standing |
| Y, existential process on the same Ω with the same codomain | source |
| t : NNReal in the conclusion's measurability clause | standing |
| Measurable (Y t) | standing |
| ω : Ω in the conclusion's path clause | source |
| Continuous (fun t ↦ Y t ω), for every ω | ruled (plan.md section 14, measurable good-event construction below) |
| t : NNReal as path parameter | standing |
| t : NNReal in the version assertion | source |
| Y t =ᵐ[P] X t for each fixed t | source |

## Source against note; note against Lean

Both signatures at
`Challenges/AnalysisBase/Stochastic/KolmogorovContinuity.lean:36` and
`:50` preserve the crucial quantifier order ∀T>0 ∃α,β,D>0 ∀s,t≤T.
No uniform-in-T constants, independence, Gaussian law or boundedness of
X is added. The note explicitly uses the lower integral, so “expectation”
is not the zero-valued Bochner fallback on a nonintegrable increment.
The bound is finite: D and both times are real and finite, α,β,D>0,
and ENNReal.ofReal is applied to a nonnegative finite expression. Hence
an infinite moment cannot satisfy hX. The exponent is 1+β, not β.
At s=t the increment and its positive power vanish on both sides.
The bound includes time zero and both endpoints T.

The conclusion uses the same sample space, not a new realization with
merely equal laws. The quantifiers are ∃Y, measurable evaluations,
∀ω continuous path, and ∀t equality almost surely. The equality event
may depend on t, exactly as Definition 2.2.2 requires. Neither target
claims that X itself is continuous or that it agrees with Y simultaneously
at all times outside one null set. The note explicitly explains this.
There is no missing Hölder exponent target: Øksendal prints continuity
only. The Euclidean-space target covers his vector-valued theorem; the
real target is an additional convenient form, not a replacement.

## Proof sketch, definitions, and generality

Fix a positive integer horizon and choose its own α,β,D. At dyadic
mesh 2^(-m), Markov's inequality and a union bound put the probability
of any neighbor increment exceeding (m+1)^(-2) below a constant times
2^(-mβ)(m+1)^(2α). This series is summable. Borel–Cantelli, followed
by a countable intersection over horizons, gives a measurable event of
probability one on which dyadic paths have a uniform modulus obtained
by summing the tail of (m+1)^(-2). On this event take their unique
continuous extensions; outside it set the whole path equal to zero.
Dyadic limits make each evaluation measurable. At a fixed real time t,
the increment moment estimate makes dyadic evaluations converge in
probability to X_t, and their pathwise limit is Y_t, so equality holds
almost surely. For R^n run this argument in each of finitely many
coordinates, using the Euclidean norm bound on each coordinate.

This also proves the two section 14 extensions independently: completion
of P is unnecessary because the good event is constructed from countably
many measurable events; all paths, rather than merely almost all paths,
can be continuous by the specified zero path on its measurable null
complement. The mathematical witnesses α,β,D may depend on X,P,T
(and n through X), but cannot depend on s,t or ω. The single process
Y may depend on all the data and the choices for countably many horizons;
it is not a separate Y for each horizon. This matches the source.

Definition body: PASS for the moment condition and the expanded version
predicate. Carrier/type: PASS, NNReal is [0,∞) and EuclideanSpace has
the correct finite-dimensional norm and complete topology. Representative
independence: PASS for fixed-time modification; it must not be confused
with invariance of path continuity under arbitrary timewise AE changes.
Characterization: PASS, the conclusion explicitly demands both a version
and continuity, not only equal finite-dimensional distributions.
Arbitrary choice: PASS, a continuous extension is determined on the good
event and a fixed zero path off it is harmless; no selected witness or
zero fallback is used to make the moment premise true. The theorem is
existential and imposes no canonical-choice claim.

Nonvacuity: X_t≡c on a one-point probability space satisfies the premise
with α=β=D=1 for every horizon, including any n. A nonconstant example
is X_t=t (or t times a unit vector), with α=2, β=1, D=1. The source's
Brownian fourth moment gives another example with α=4, β=1 and
D=n(n+2) when n>0; n=0 is handled by any positive D. Thus continuity
is not being obtained from inconsistent hypotheses.

The exponent conditions have no gratuitous finite-Lp restriction: α>0
is an existential moment order, not a universal endpoint theorem. β>0
provides summability. The target space is complete and finite-dimensional;
no infinite-dimensional compactness or differentiability is silently
used. Compact-support density, L∞ duality and weak L¹ subsequence traps
are absent. There is no division or derivative in the statement.

Verdict: PASS

The local constants, moment interpretation, vector-valued setting,
modification quantifiers and continuous measurable witness all faithfully
express Theorem 2.2.3; the mild generalizations have the construction above.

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
