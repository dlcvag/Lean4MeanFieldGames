# Dynkin formula — independent Codex comparison

## Premises reconstructed from the source before opening the note or Lean

Source: `literature/books/foundations/Oksendal2003.pdf`, Definition 7.1.1,
pp. 116–117, Theorem 7.3.3 and following convention, pp. 126–127,
and Theorem 7.4.1 with Remark (i), p. 127. This source-first record was
written before opening either the note or the challenge.

For every time-homogeneous Itô diffusion X with deterministic initial state
x in R^n, driven by m-dimensional Brownian motion on a probability space,
the drift b and diffusion coefficient sigma are globally Lipschitz (7.1.5).
The Brownian filtration and its stopping-time convention are standing data;
Q^x is the law of this diffusion from x, and E^x denotes its expectation.
The generator A agrees on C_c^2(R^n) with the second-order differential
operator L = b dot grad + (1/2) trace(sigma sigma^T Hessian).

For every real-valued f in C_c^2(R^n), and every stopping time tau with
E^x[tau] finite, E^x[f(X_tau)] = f(x) + E^x[integral_0^tau A f(X_s) ds].
Remark (i) allows every C^2 function f when tau is the first exit time of a
bounded set, still requiring E^x[tau] finite. The remark does not state an
openness restriction on the bounded set. No ellipticity or nondegeneracy is
assumed. Neither conclusion contains a freely chosen numerical constant.

## Verdict and comparison

Verdict: PASS

The note and both challenge targets faithfully state Theorem 7.4.1 and
Remark (i). The cited `MR2001996` is the sixth-edition Øksendal entry in
`bibliography/mfgv10_nn.bib:11622`; the supplied PDF is its sixth corrected
printing. The formulas on printed p. 127 (PDF page 157) were checked in a
render as well as extracted text. The Brownian convention, SDE assumptions
and (5.2.5) were checked on pp. 13–15, 70, 116–117, and the meaning of
`C_0^2` on p. 124. Example 7.2.2, p. 119, establishes Borel sets as the
standing measurable-set setting for exit times. Thus the note's Borel
qualification is not an unexplained open-set restriction.

The target signatures are at
`Challenges/AnalysisBase/Stochastic/DynkinFormula.lean:35` and `:51`.
Their `IsItoDiffusion` is
`lean/AnalysisBase/Spec/Stochastic/ItoDiffusion.lean:55`, not a bundle of
martingale/generator conclusions. The note uses exactly the same `L` and
stopped time as the Lean. Writing `L` in Remark (i) is the local differential
reading of the source's `A`; a general C² function need not be in the global
generator domain. The restriction to a bounded stopped path justifies that
reading by a cutoff. No extra boundedness of the entire function or its
derivatives is assumed in the second target.

## Shared binders and expanded diffusion hypotheses

Each row applies separately to each occurrence in this note's target(s).
`IsItoDiffusion` is expanded here, including its inherited Brownian fields;
no substantive field is hidden behind the bundle name. Internal quantifiers
of definitions are distinguished from hypotheses imposed on the theorem.

| Binder or hypothesis | Classification | Meaning and evidence |
|---|---|---|
| `Ω : Type*` | standing | Underlying sample space in Chapters 2–7. |
| `mΩ : MeasurableSpace Ω` | standing | Its sigma algebra. |
| `n : ℕ` | source | State dimension in Definition 7.1.1; the zero-dimensional boundary is checked below. |
| `m : ℕ` | source | Brownian dimension in Definition 7.1.1; zero noise reduces to an ODE. |
| `b : R^n → R^n` | source | Time-independent drift, (7.1.4). |
| `σ : R^n → Fin n → Fin m → ℝ` | source | Time-independent matrix coefficient, (7.1.4). |
| `B : ℝ≥0 → Ω → R^m` | standing | Brownian driver from zero. |
| `ℱ : Filtration ℝ≥0 mΩ` | ruled (plan.md, section 14) | A compatible filtration rather than just the natural one; proof sketch below verifies this extension. |
| `P : Measure Ω` | standing | Probability law; normalization follows from the expanded Brownian fields, even when `m=0`. |
| `hX : IsItoDiffusion ...`, or its value at a starting state | source | Definition 7.1.1, with all fields listed below. |
| Initial time argument `0` in `IsItoDiffusion` | standing | The source convention `X^x = X^{0,x}`. |
| `IsItoDiffusion.exists_lipschitz` | source | The combined Euclidean/Frobenius Lipschitz bound (7.1.5). |
| Its existential `D : ℝ` | source | May depend on `b,σ` but is uniform in both state variables. |
| Its universal state `y` | source | Every first comparison point. |
| Its universal state `z` | source | Every second comparison point. |
| `IsItoDiffusion.brownian` | standing | Brownian motion relative to the filtration. |
| `IsFilteredPreBrownianMotion.toIsPreBrownianMotion` | typing | Inherited bundle; its two substantive fields follow. |
| `IsPreBrownianMotion.isPreBrownianReal_coord` | standing | Each centered coordinate has the real Brownian finite-dimensional laws; Definition 2.2.1 and (2.2.15). |
| Coordinate index `i : Fin m` in that field | typing | Indexes the Brownian coordinates. |
| `IsPreBrownianMotion.iIndepFun_coord` | standing | Independence of the coordinate paths, (2.2.15); also forces `P(univ)=1`. |
| `IsFilteredPreBrownianMotion.adapted` | standing | `B_t` is measurable at time `t`. |
| `IsFilteredPreBrownianMotion.indep_sub` | standing | Brownian increment independent of the past sigma algebra. |
| Time `s` in `indep_sub` | source | Every nonnegative starting time of an increment. |
| Time `t` in `indep_sub` | source | Every nonnegative ending time. |
| Premise `s ≤ t` in `indep_sub` | source | Forward increments. |
| `IsItoDiffusion.measurable_brownian` | standing | Jointly measurable Brownian version, the convention on p. 15. |
| `IsItoDiffusion.ae_continuous_brownian` | standing | Almost surely continuous Brownian paths, pp. 13–15. |
| `IsItoDiffusion.measurable` | standing | Joint measurability of the solution, Chapter 5's process convention. |
| `IsItoDiffusion.adapted` | source | (5.2.4), relative to the compatible filtration. |
| `IsItoDiffusion.ae_continuousOn` | source | Continuous solution of Theorem 5.2.1 on `[0,∞)`. |
| `IsItoDiffusion.lintegral_sq_lt_top` | source | The square-integrability property (5.2.5) on every finite interval. |
| Universal endpoint `T : ℝ≥0` in that field | source | Every finite time horizon. |
| `IsItoDiffusion.ae_eq` | source | Integrated SDE (7.1.4), in each coordinate and at every time. |
| Universal time `t` in `ae_eq` | source | Every time after the initial time. |
| Premise `t ≥ 0` in `ae_eq` | typing | The nonnegative-time type already implies it. |
| Coordinate index `i : Fin n` in `ae_eq` | typing | Equality of vectors expressed coordinatewise. |
| Time variable `r` and coordinate `j : Fin m` in the integrals/sum | typing | Bound integration and matrix-summation variables. |
| Sample variable `ω` in the a.e. fields and integrals | standing | Almost-sure/evaluation and expectation quantifiers on the source probability space. |
| `f : R^n → ℝ` | source | Scalar-valued test function. |
| `hf : ContDiff ℝ 2 f` | source | Two continuous derivatives. |
| `hfc : HasCompactSupport f`, where present | source | Global compact support in `R^n`, exactly the source's `C_0^2`. |

## Internal integral definitions: binders and fields

These are construction data quantified inside `itoIntegralW`, not additional
assumptions on `X`. The source is Section 3.1, (3.1.9)–(3.1.10), and Section
3.3, Definition 3.3.2 and (3.3.1). The relevant code is
`lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:64`, `:85`, `:108`, `:121`,
`:135`, and `lean/AnalysisBase/Spec/Stochastic/ItoIntegralW.lean:62`.

| Binder or hypothesis | Classification | Meaning and evidence |
|---|---|---|
| Internal `S,T : ℝ≥0` | source | Integral interval, specialized here to `0,t`. |
| Internal scalar driver `B`, filtration `ℱ`, law `P` | source | One coordinate of the Brownian integral's data. |
| Internal integrand `f : ℝ≥0 → Ω → ℝ` | source | Here the entry `σ_ij(X)`. |
| Candidate limit `X : Ω → ℝ` inside `itoIntegralW` | source | Limit random variable in (3.3.1), not the external diffusion binder. |
| Sequence `φ : ℕ → (ElementaryGen ℱ S T →₀ ℝ)` | source | Approximating elementary processes of Section 3.3. |
| Sequence index `n : ℕ` inside the convergence condition | typing | Index of that approximation. |
| Tolerance `ε : ℝ` | source | Every positive tolerance for convergence in probability. |
| Premise `0 < ε` | source | Positive tolerance. |
| Energy-error convergence condition | source | Integrated squared errors tend to zero in probability, Section 3.3. |
| `TendstoInMeasure ... X` condition | source | Elementary stochastic integrals converge in probability to the candidate limit. |
| `ElementaryGen.a : ℝ≥0` | source | Left endpoint of an elementary interval. |
| `ElementaryGen.b : ℝ≥0` | source | Right endpoint. |
| `ElementaryGen.e : Ω → ℝ` | source | Elementary random coefficient. |
| `ElementaryGen.le_a : S ≤ a` | source | Interval lies after its lower endpoint. |
| `ElementaryGen.a_le_b : a ≤ b` | source | Ordered interval. |
| `ElementaryGen.b_le : b ≤ T` | source | Interval lies before its upper endpoint. |
| `ElementaryGen.measurable_e` | source | Coefficient known at the left endpoint. |
| `ElementaryGen.bounded_e` | source | Bounded elementary coefficient. |
| Its bound `C` | source | May depend on this elementary generator. |
| Its universal `ω` | source | Bound holds over the sample space. |
| Summation variables `g` and scalar `c` | typing | Finite linear combinations of elementary generators. |

## Definition checks and hidden assumptions

**`IsItoDiffusion`: body PASS; carrier/type PASS; representatives PASS;
characterization PASS; choice dependence PASS.** Its body specifies the
actual Lipschitz SDE, Brownian law, solution regularity, and moments, not the
Dynkin or Feynman–Kac conclusion. The state and driver are finite-dimensional
Euclidean spaces with their Euclidean norms; the displayed matrix norm is
Frobenius, as (5.2.1) prescribes. The SDE is a.e. for each deterministic time.
Continuity and the continuous stochastic-integral version promote the
rational-time identities to an indistinguishable solution, so this does not
leave arbitrary random-time values unconstrained. There is no assumption of
the desired expectation identity. The compatible-filtration extension has
an independent proof: Lipschitz coefficients and the moment bound make each
`σ_ij(X)` square integrable on finite time intervals; adaptedness and joint
measurability give the usual progressive representative for integration;
Brownian independence of increments supplies the isometry and martingale
property. All arguments below use only those properties. A natural Brownian
filtration is an instance. Removing completeness/right continuity from the
listed filtration does not alter identities proved after usual augmentation.

**`timeVolume`: body PASS; carrier/type PASS; representatives PASS;
characterization PASS; choice dependence PASS.** The measurable embedding
of nonnegative reals pulls Lebesgue measure back, then restricts to `[S,T]`.
All intervals here start at zero and end at a nonnegative finite time, and
endpoints have zero mass. There is no use of a reversed interval.

**`itoIntegralW` and elementary integrals: body PASS on the present domain;
carrier/type PASS; representatives PASS a.e.; characterization PASS;
choice dependence PASS a.e.** The elementary integral is the source's
finite sum of `e(B_b-B_a)`. Bounded `e` and Brownian finite second moments
exclude its `MemLp` zero fallback. Lipschitz growth and the solution's
moment field imply the actual coefficient integrands are in the source's
square-integrable class on every finite interval (hence also its local
class `W`). Approximation and the Itô isometry identify the probability
limit, so the `if` fallback cannot be used to fake the SDE. `Classical.choose`
selects a probability-limit representative; uniqueness in probability gives
a.e. equality of any two choices. These pointwise representatives enter
only a.e. SDE equalities. This is independence of the relevant equivalence
class, not an assertion that the chosen functions agree at every sample.

**`diffusionOperator`: body PASS; carrier/type PASS; representatives PASS;
characterization PASS under `hf`; choice dependence PASS under `hf`.**
`lean/AnalysisBase/Spec/Stochastic/Generator.lean:54` is the drift term plus
one half of the full covariance/Hessian contraction. Both off-diagonal
terms are present. `hf` guarantees the first and iterated Fréchet derivatives
exist; none of their default zero values is used. It is the classical
operator `L`, identified with `A` on compactly supported C² functions.

The probability normalization is not missing: the independent-coordinate
field implies it using the empty-family independence identity, including
for `m=0`; see `Mathlib/Probability/Independence/Basic.lean:789`.
For `m=0` the SDE and argument reduce to the deterministic chain rule for a
Lipschitz flow, on a probability space. For `n=0` the state is a singleton
and the spatial operator is zero. These boundary dimensions introduce no
counterexample or vacuous probability assumption.

## Target-specific binders

| Binder or hypothesis | Classification | Meaning and evidence |
|---|---|---|
| `x : R^n` in both targets | source | Arbitrary deterministic starting state. |
| `X : ℝ≥0 → Ω → R^n` in both targets | source | Any diffusion satisfying the displayed SDE from `x`. |
| `τ : Ω → WithTop ℝ≥0` in the first target | source | Nonnegative extended stopping time. |
| `hτ : IsStoppingTime ℱ τ` | source | Exactly the stopping-time premise of Theorem 7.4.1. |
| `hτi : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞` | source | Finite expectation of the nonnegative stopping time. |
| `G : Set R^n` in the second target | source | The bounded set of Remark (i). |
| `hG : MeasurableSet G` | standing | Borel sets for exit times, Example 7.2.2 p. 119 and the measurable-set convention p. 122. |
| `hGb : Bornology.IsBounded G` | source | Boundedness in Remark (i). |
| `hτi` for the first exit time in the second target | source | The same finite-expectation requirement, not merely a.s. finiteness. |
| Integration variables `ω` and `s` in both conclusions | typing | Sample and time variables of the iterated expectation. |
| Path variable `t` in `firstExitTime G 0 (fun t ↦ X t ω)` | typing | One path extracted from the process. |

## Exit-time definition, proof sketch, and junk-value checks

**`firstExitTime`: body PASS; carrier/type PASS; representatives PASS;
characterization PASS; choice dependence PASS.**
`lean/AnalysisBase/Spec/Stochastic/FirstExitTime.lean:39` takes the infimum
of exactly the strictly positive exit times, with the empty-set infimum
`⊤`. It is not Mathlib's different `t ≥ 0` hitting convention. It depends
on the whole path; indistinguishable modifications preserve it almost
surely. A modification only at each time separately is made harmless here
by the a.s. continuous-path requirement and joint measurability.

**`stoppedValue` and `untopA`: body PASS a.e.; carrier/type PASS;
representatives PASS a.e.; characterization PASS a.e.; choice dependence
PASS a.e.** `Mathlib/Probability/Process/Stopping.lean:796` evaluates `X`
at `(τ ω).untopA`. The finite lower integral, together with the time's
(a.e.) measurability, forces `τ < ∞` a.s.; therefore the arbitrary value
at `⊤` is on a null set. The same applies to the explicit first-exit-time
expression in the second conclusion. In particular, a real-valued junk
integral of an infinite stopping time is not used to establish finiteness.

For the first target, apply Itô to `f(X_{τ∧k})`. On the compact support of
`f` and its derivatives, `b,σ` are bounded. The stochastic integral's second
moment is bounded by a constant times `E[τ]`, and hence its stopped value
has mean zero. Also `Lf` is bounded globally and vanishes off the compact
support, so the drift integral has absolute expectation at most
`‖Lf‖∞ E[τ]`. Dominated convergence and the stopped-integral L² bound give
the asserted identity. The left expectation is integrable because `f` is
bounded. This proof works in any Brownian-compatible filtration.

For the second target let `K = closure G ∪ {x}`. It is compact, and every
continuous diffusion path up to its finite first exit lies in `K`, including
the endpoint. Choose a smooth compactly supported cutoff equal to one near
`K`; apply the first identity to its product with `f`. The cutoff does not
alter `f`, its first two derivatives, or either integral along the stopped
path. Thus there is no need for compact support of the original `f`.
For a Borel `G`, the continuous adapted path has a first-exit time that is
a stopping time in the usual augmentation (the debut/measurable-projection
argument); Brownian motion remains Brownian there. This gives the identity
on the original measure space as an a.e. identity without imposing usual
conditions on the original filtration. It also establishes the needed a.e.
measurability of the exit time and stopped integrands. This verifies the
filtration generalization under plan.md section 14 rather than treating an
unapproved design-log entry as a ruling.

No hypothesis `x ∈ G` is added. If exit occurs instantly the formula is
`f(x)=f(x)` with a zero-length integral; if `x` is on the boundary and the
path immediately enters `G`, the strict exit-time definition still agrees
with the source. Infinite-lifetime paths have probability zero under `hτi`.
Empty `G` also gives time zero. All these cases are correctly quantified.

Non-vacuity: standard Brownian motion with `b=0, σ=I`, a compactly supported
smooth `f`, and a deterministic finite stopping time satisfies the first
hypothesis set. Brownian motion started in a finite-radius ball in positive
dimension has finite mean first exit and supplies a nontrivial instance of
the second. Alternatively a constant-speed deterministic drift exits a
bounded interval in a deterministic finite time. These are mathematical
witnesses, not claims that a Lean witness was newly built in this audit.

There is no existential constant or witness in either conclusion. Bounds
and cutoffs in the proof may depend on `b,σ,f,G,x` and the stopping-time law;
none leaks into or weakens the public identity. The two targets cover the
entire claimed theorem and remark, not only bounded deterministic times or
open balls. The source's Remark (ii) is only a bibliographic pointer and is
not falsely claimed as another result here.

## Mechanical warnings, readability, and audit limits

The read-only `mfg.py coherence` run on the current existing export reported
`coherence: 1839 notes, 0 problems`, with no `warning:` lines. Its separate
project-wide informational notice was that 441 upstream declarations in
statements have no note yet; it identified no warning for this statement.
Independent textual inspection of the local closure found no argument-free
`Prop` used as an unproved assertion: the local diffusion and Brownian
predicates are parameterized, and the conclusion is not a hidden field.

The hypotheses have ordinary mathematical meanings; no abstract algebraic
carrier obscures the Euclidean stochastic-calculus setting. No use is made
of scalar `L∞` duality or an `L¹` weak-subsequence claim. Global compact
support is actually in `R^n`, not support interpreted only on a restricted
measure space, and the vector space has the required Hilbert geometry.

This is a fidelity audit of target statements. The challenge configuration
names a future solution module; no production declaration with the requested
name currently exists under `lean/AnalysisBase/Stochastic/`. The targets use
`sorry`, as permitted for challenges, and no compiled proof or sorry-free
challenge result is claimed here. The note, challenge and exact requested
names agree. No other comparison or seeded-audit fixture was read.

Form validation: `mfg.py audit-form` was run on this comparison and passed.
