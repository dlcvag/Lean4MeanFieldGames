# Brownian motion and a ball: fidelity comparison

## Source premises reconstructed before reading the note or Lean

The source is `literature/books/foundations/Oksendal2003.pdf`, Example 7.4.2,
printed pp. 127–128, equations (7.4.2)–(7.4.5). These premises were written
before opening the note, solution declarations, or challenge.

The probability space is complete under the standing convention on printed
p. 8. Brownian motion has independent stationary Gaussian increments,
continuous sample paths, and its displayed starting point almost surely.
Time ranges over the nonnegative reals. For every integer dimension n ≥ 1,
every starting point a in Euclidean R^n, and every radius R with |a| < R,
let τ_K be the first exit time from the open ball K = {x : |x| < R}.
Then τ_K is almost surely finite and E^a[τ_K] = (R² − |a|²)/n. The displayed
condition implies R > 0. No extra integrability hypothesis is imposed on the
exit time: its finite expectation is part of the conclusion.

For every dimension n ≥ 2 and every b with |b| > R, with a genuine ball
R > 0, let T_K = inf{t > 0 : B_t ∈ K}. In dimension two the probability of
finite T_K is one. In dimensions n > 2 it is (|b|/R)^(2−n). This is hitting
the open ball, not merely its boundary. The argument uses annuli and a limit
in their outer radius; it introduces no additional hypotheses. The answer
may depend on n, R and |b| only, not on a particular probability-space model.

## Verdict and scope

Verdict: PASS

All four targets preserve the source conclusions and their dimension and
starting-point conditions. The lower integral asserts finiteness instead of
assuming it. The integer exponent is negative in the transient case; it is
not truncated natural subtraction. This is a fidelity verdict on the target
statements, not a proof or implementation verdict: the declarations occur in
`Challenges/AnalysisBase/Stochastic/BrownianMotionBall.lean:34`, `:45`, `:56`
and `:66`; no corresponding production declarations were found in `lean/`.
Their challenge proofs are `sorry`, as permitted for targets.

The citation key `MR2001996` resolves in `bibliography/mfgv10_nn.bib` to the
sixth edition and the DOI of the supplied PDF (sixth corrected printing, 2013). The source pages and equations
above agree with the note's citation. No other comparison was consulted.

## Binder and hypothesis table

Repeated binders are listed once with their occurrences identified. The four
targets below are abbreviated exit, mean, recurrence, and transience.

| Binder or hypothesis | Classification | Meaning and source check |
| --- | --- | --- |
| `Ω : Type*` (all four) | typing | Carrier of the source probability space. |
| `mΩ : MeasurableSpace Ω` (all four) | typing | Its sigma algebra; arbitrary type universe has no mathematical effect. |
| `P : Measure Ω` (all four) | ruled (plan.md section 14, The setting) | General measure-space presentation; Brownian finite-dimensional laws force total mass one. Completion is unnecessary for these a.e./outer-measure assertions; proof below. |
| `n : ℕ` (exit, mean, transience) | source | Source dimension. Recurrence fixes `n = 2` in its carrier. |
| `hn : 0 < n` (exit, mean) | source | Exactly `n ≥ 1`. |
| `hn : 2 < n` (transience) | source | Exactly `n > 2`. |
| `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)` (or `Fin 2`) | source | Brownian motion, here started at zero; `a+B` has the source starting law. |
| `ℱ : Filtration ℝ≥0 mΩ` (all four) | ruled (plan.md section 14, The setting) | Any compatible Brownian filtration, including the source's natural filtration; the results depend only on the process law. |
| `hB : IsFilteredPreBrownianMotion B ℱ P` (all four) | standing | Bundles the Brownian and filtration conditions, expanded below. |
| `hB.toIsPreBrownianMotion` | ruled (owner decision, docs/STOCHASTIC_PLAN.md, ST1) | Coordinate characterization of the source's vector Brownian law. |
| `hB.isPreBrownianReal_coord : ∀ i, IsPreBrownianReal (B_i−0) P` | source | Definition 2.2.1 and (2.2.15), every coordinate, with zero initial mean and variance equal to time. |
| `hB.iIndepFun_coord` | source | Independence of the entire coordinate processes in (2.2.15), not just independence at one time. |
| `hB.adapted : Adapted ℱ B` | standing | Every `B_t` is measurable for the chosen Brownian history. |
| `hB.indep_sub : ∀ s t, s ≤ t → Indep (σ(B_t−B_s)) (ℱ s) P` | standing | Vector increments are independent of past information; the natural filtration has this property by (2.2.11). |
| `hBm : Measurable (Function.uncurry B)` (all four) | standing | Jointly measurable continuous Brownian version; source p. 15 and the canonical continuous-path convention. |
| `hBc : ∀ᵐ ω ∂P, Continuous (B · ω)` (all four) | standing | The continuous Brownian version explicitly fixed on source p. 15. |
| `a : EuclideanSpace ℝ (Fin n)` (or `Fin 2`) | source | Arbitrary fixed initial point; called `b` in the source hitting calculation. |
| `R : ℝ` (all four) | source | Ball radius. |
| `ha : ‖a‖ < R` (exit, mean) | source | Starts strictly inside; implies `R > 0`. |
| `hR : 0 < R` (recurrence, transience) | standing | A positive-radius ball in the source annulus argument. |
| `ha : R < ‖a‖` (recurrence, transience) | source | Starts strictly outside its closure. |
| `ω` in the a.e. or integral conclusions | source | Random outcome; a.e. is taken with respect to the same `P`. |
| `t : ℝ≥0` and `0 < t` in the existential hitting event | source | A strictly positive finite hitting time, equivalent to `T_K < ∞`. |
| `firstExitTime` parameter `E` | typing | Here the concrete Euclidean path space. |
| `firstExitTime` parameter `H` | source | Here exactly the open ball `Metric.ball 0 R`. |
| `firstExitTime` parameter `a` (time, distinct from initial point) | source | Here fixed at zero, the source exit-time starting time. |
| `firstExitTime` parameter `w` | source | Here `t ↦ a + B t ω`. |
| Bound `t` and condition `0 < t ∧ w t ∉ H` in `firstExitTime` | source | Exactly the set whose infimum defines the source exit time. |

The upstream `IsPreBrownianReal` has the single field `hasLaw`, quantified
over every finite set of times; it specifies the full Gaussian Brownian
finite-dimensional law. This was checked in
`.lake/packages/mathlib/Mathlib/Probability/BrownianMotion/Basic.lean:75`.
In each target the dimension is positive, so there is a coordinate and this
law forces `P univ = 1`: neither the zero measure nor an infinite measure
can witness the hypotheses. There are no further project-defined bundles
hidden in these target statements.

## Source against note, and note against Lean

The four numbered clauses of the note are the four substantive conclusions
of Example 7.4.2. Conditions `n ≥ 1`, `n = 2`, `n > 2`, strict inequalities
on the starting radius, and positive hitting time are all preserved.
`Metric.ball 0 R` uses the Euclidean norm because the carrier is
`EuclideanSpace`, not the sup norm on a function type. Renaming the source's
exterior starting point `b` to `a` changes no dependency.

The mean target uses `ENNReal.ofReal ((R^2−‖a‖^2)/n)`. Its argument is strictly
positive and finite: `0 ≤ ‖a‖ < R` and `n > 0`. It cannot silently clip a
negative value to zero. The first target `τ ≠ ⊤` is exactly finiteness in
`WithTop ℝ≥0`, which has no negative infinity. The transience exponent is
`2 - (n : ℤ)` and power is the integer power of a positive real number.
Thus it is the source exponent `2−n`, not the erroneous natural-number
subtraction which would always yield zero for `n > 2`. Because `‖a‖/R > 1`
and the exponent is negative, the note's additional displayed `< 1`
follows from the equation and hypotheses; no probabilistic conclusion is lost.

The source writes a finite first hitting time; the target writes existence
of `t > 0` with `a+B_t` inside the open ball. The infimum of an empty subset
of nonnegative extended times is top, and a nonempty set has a finite member,
so these are equivalent. On continuous paths the hitting event is also,
up to a null set, the union over positive rational times of membership in
the open ball. This validates its measurability for the probability formula.

The note correctly supplies the source's omitted open-ball step: apply the
sphere-hitting calculation at radii `r < R` and let `r ↑ R`. The event of
hitting the open radius-`R` ball is the increasing union of these events.
No change to the result or new source misprint is needed.

## Definitions and generality: separate checks

`firstExitTime`, at `lean/AnalysisBase/Spec/Stochastic/FirstExitTime.lean:39`:
body **PASS**, since `sInf` is taken over precisely the strictly later exit
times; carrier **PASS**, since `WithTop ℝ≥0` retains a possible infinite
exit; representative independence **PASS** for indistinguishable paths,
which is the appropriate notion for an exit time; characterization **PASS**,
since this is the defining infimum, not merely a property of a stopping
time; arbitrary-choice check **PASS**, since no choice of an exit witness
is made and an empty set correctly gives top. Individual pointwise-in-time
modifications need not preserve exit times without continuity; the explicit
common a.e. path-continuity hypothesis prevents that known trap here.

`IsPreBrownianMotion` and `IsFilteredPreBrownianMotion`, in the two matching
Spec modules: bodies **PASS**, since they specify all coordinate laws,
coordinate-process independence, adaptedness and vector independence of
increments; carriers **PASS**, since the state space is finite-dimensional
Euclidean and the time axis is nonnegative real; representative independence
**PASS** under indistinguishable modifications; characterization **PASS**
with the continuous-path assumption, by the product of the coordinate
Gaussian transition kernels; arbitrary-choice check **PASS**, since these
are predicates, with no chosen random path or zero fallback. ST1 records
the coordinate presentation. Ordinary finite-dimensional distributions
alone would not characterize the needed path properties; `hBc` supplies them.

For the general measure-space and filtration presentation allowed by
`plan.md` section 14, the proof sketch is as follows. On the full-measure set
of continuous paths use rational-time evaluations to construct the measurable
path-valued version. Its pushforward law is Wiener measure, since cylinder
laws are fixed by the independent coordinate Gaussian laws and cylinders
generate the Borel sigma algebra of continuous paths. Exit-time and open-ball
hitting assertions are determined by those paths and therefore have the
same values as on the canonical complete Wiener space. Completing the base
measure changes neither these a.e. assertions nor their lower integrals or
the measures of null-measurable events. Enlarging the filtration compatibly
changes no path law. This serves the library's use of Brownian motions on
arbitrary underlying probability spaces without altering the Euclidean
geometry or adding a substantive premise to Example 7.4.2.

## Vacuity, junk values, constants and strength

A concrete mathematical witness is the canonical continuous Wiener process
in the indicated positive dimension, its natural filtration, and Wiener
probability measure; take `a = 0`, `R = 1` for the first two targets and
`a = 2e₁`, `R = 1` for the latter two. A formal Lean existence witness was
not built in this audit; the project's missing-witness convention ST5 is
not confused with mathematical inconsistency of these assumptions.

The expectation is a lower integral, so a divergent exit time cannot become
a zero Bochner integral. There is no `fderiv`, no `untopA`, no stochastic
integral choice, and no division by a possible zero in these conclusions.
The exit-time nonmeasurability of arbitrary bad paths does not create an
escape: continuous Brownian paths give an a.e. measurable exit functional.
The exact expectation depends only on dimension, radius and initial norm;
the exact hitting probability has the same dependencies. An existential
hitting time may depend on the sample path, as in the source, with no
uniform deterministic time bound asserted. These are the full exit,
recurrence and transience conclusions, not auxiliary annulus lemmas.

All hypotheses have standard probabilistic meanings and the statement is
readable in those terms. The four listed known traps about compact support,
`(L∞)*`, vector-valued duality and weak compactness in `L¹` do not occur.
The relevant additional trap, full path law versus one-time laws, is excluded
by coordinate-process independence and common a.e. path continuity.

## Mechanical warnings and form check

The parent auditor ran read-only `mfg.py coherence` against the current
export: `coherence: 1839 notes, 0 problems`. Its only note was that 441
upstream declarations in project statements have no note yet. It emitted
no mechanical warning for these targets, including no zero-argument
`Prop` in their closure. Direct inspection of the above Spec closure found
no fixed proposition smuggled in as a hypothesis. `mfg.py audit-form` was
run on this comparison and accepted its verdict and binder table. No audit
record, proof, note, challenge, or source was changed.
