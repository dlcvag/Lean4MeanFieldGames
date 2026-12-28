# Fidelity comparison: Itô diffusion Feller continuity

Auditor: codex (OpenAI). Date: 2026-12-19.

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/foundations/Oksendal2003.pdf`, sixth edition,
sixth corrected printing; bibliography key `MR2001996`, checked against
`bibliography/mfgv10_nn.bib`. This section was written before opening the
note, its Lean declarations, or its challenge.

Lemma 8.1.4, printed pp. 143-144, fixes an arbitrary time `t >= 0` and
sets `u(x) = E^x[g(X_t)]` for every starting point `x` in `R^n`.
The opening hypothesis is that `g: R^n -> R` is measurable and bounded
below. Part (a) adds lower semicontinuity of `g` and concludes lower
semicontinuity of `u`; this expectation may be positive infinity, since
there is no upper bound or integrability assumption. Part (b) assumes
that `g` is bounded and continuous, and concludes continuity of the
finite real-valued expectation. No ellipticity is assumed.

Standing assumptions come from Definition 7.1.1 and (7.1.4)-(7.1.7),
printed pp. 116-117: a time-homogeneous diffusion has deterministic
initial point `x`, state space `R^n`, driving `m`-dimensional Brownian
motion on a probability space, and globally Lipschitz coefficients
`b: R^n -> R^n`, `sigma: R^n -> R^(n x m)`. The same coefficients are
used for every initial point. Theorem 5.2.1, p. 70, supplies continuous
adapted solutions with finite second moments on bounded time intervals.
For autonomous Lipschitz coefficients the linear growth bound follows
from their values at zero. Expectations under the starting-point laws
can equivalently be computed using solutions on the fixed Brownian
probability space.

The proof uses the estimate `E[|X_t^x-X_t^y|^2] <= C(t)|x-y|^2`, with
`C(t)` independent of `x,y`, then an almost-sure convergent subsequence
and Fatou for (a), or bounded convergence for (b). Thus the theorem is
about continuity in the starting point for each fixed time, and does
not assert the strong Feller property for merely measurable inputs.


## Source against note and note against Lean

The note's two numbered statements agree with the signatures at
`Challenges/AnalysisBase/Stochastic/FellerContinuity.lean:28` and
`Challenges/AnalysisBase/Stochastic/FellerContinuity.lean:40`. These are
stated challenge targets with `sorry`; the configured solution module is
absent from this checkout. This is a fidelity audit, not a proof-completion
claim. The challenge imports only Mathlib and the independent specification.

Part (b) preserves bounded continuous real functions, every initial point,
every nonnegative time, and the same coefficients for the whole family.
The expectation's boundedness follows directly from the input bound even
though the Lean conclusion only states continuity.

Part (a) explicitly uses nonnegative extended-valued functions and the lower
Lebesgue integral. The note discloses this range convention. If a source
function satisfies `g >= -C`, set `q=ENNReal.ofReal (g+C)`. It is lower
semicontinuous, and `E[g]=E[q]-C` in the extended-real sense. Translation
therefore recovers the full lower-bounded source assertion, including
positive-infinite expectations. Conversely, Fatou applies directly to
extended nonnegative values. No signed nonintegrable Bochner expectation
is substituted for this extended expectation. The citation is correct.

## Binder and hypothesis classification

Common rows apply to both targets; rows marked (a) or (b) distinguish
reused binder names. Inherited fields are expanded in the next table.
Universe levels and the implicit type arguments only carry the displayed
spaces and are typing information.

| Binder or hypothesis | Classification | Meaning and provenance |
|---|---|---|
| `Ω : Type*` | ruled (plan.md section 14, measure theory) | Arbitrary sample space; the proof below does not require the completed canonical realization. |
| `mΩ : MeasurableSpace Ω` | typing | Event sigma algebra. |
| `n : ℕ` | source | Finite state dimension. |
| `m : ℕ` | source | Finite noise dimension. |
| `b` | standing | Autonomous drift (7.1.4). |
| `σ` | standing | Autonomous diffusion matrix. |
| `B` | standing | One Brownian driver for the starting-point family, as in the source proof. |
| `ℱ` | ruled (plan.md section 14, measure theory) | Any admissible Brownian filtration; proof below. |
| `P` | standing | Brownian probability law, enforced by the bundle. |
| `X` | source | Family of solutions from all initial points. |
| `hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P` | standing | Every family member solves the same Lipschitz SDE. |
| Its initial point `y` | source | Every deterministic starting point. |
| (a) `g : R^n -> ℝ≥0∞` | ruled (plan.md section 7, restricted statements; section 14, measure theory) | Disclosed nonnegative representation, with full source recovery by translation and extended-valued Fatou. |
| (a) `hg : LowerSemicontinuous g` | source | Lower semicontinuity of the reward. |
| (b) `g : R^n -> ℝ` | source | Real test function. |
| (b) `hg : Continuous g` | source | Continuous test function. |
| (b) `hgb : ∃ M, ∀ y, abs (g y) ≤ M` | source | Globally bounded test function. |
| Its bound witness `M` | source | One finite bound independent of the initial point. |
| Its point `y` | source | The bound applies globally. |
| `t : ℝ≥0` | source | Every fixed nonnegative time, including zero. |
| Conclusion point `x` | source | Continuity/semicontinuity on the whole state space. |
| Integral variable `ω` | typing | Sample-space integration. |

### Fields of every diffusion hypothesis, including inherited bundles

The rows below apply separately to each `hX`, `hX'`, and each `hY y` or
`hX y` used in the statement. There is no assumption of the target theorem
inside the bundle. Source references are Definition 7.1.1, Theorem 5.2.1,
Brownian conventions of Chapter 2, and the elementary-integral construction
of Sections 3.1 and 3.3.

| Binder or hypothesis | Classification | Meaning and provenance |
|---|---|---|
| `IsItoDiffusion.exists_lipschitz` | standing | Global Lipschitz condition (7.1.5). |
| Its witness `D : ℝ` | standing | One coefficient bound independent of states and time. |
| Its state variable `y` | standing | Every first state in the bound. |
| Its state variable `z` | standing | Every second state in the bound. |
| Its index `i : Fin n` | typing | State coordinate in the Frobenius norm. |
| Its index `j : Fin m` | typing | Noise coordinate in the Frobenius norm. |
| `IsItoDiffusion.brownian` | standing | Brownian driver for the filtration. |
| `IsItoDiffusion.measurable_brownian` | standing | Jointly measurable Brownian version, source pp. 11, 15. |
| `IsItoDiffusion.ae_continuous_brownian` | standing | Continuous Brownian version, p. 15. |
| `IsItoDiffusion.measurable` | standing | Jointly measurable solution version used in stochastic integration. |
| `IsItoDiffusion.adapted` | standing | Adaptedness, (5.2.4). |
| `IsItoDiffusion.ae_continuousOn` | standing | Continuous solution on its lifetime, Theorem 5.2.1. |
| `IsItoDiffusion.lintegral_sq_lt_top` | standing | Finite expected time-integrated squared norm, (5.2.5), on every finite horizon. |
| Its horizon `T : ℝ≥0` | standing | Every finite time interval. |
| `IsItoDiffusion.ae_eq` | standing | Integrated SDE (7.1.4), not a Markov or continuity assumption. |
| Its equation time `t` | standing | Every time after the initial time. |
| Its hypothesis `s ≤ t` | standing | Equation on the source's lifetime. |
| Its coordinate `i : Fin n` | typing | Every coordinate of the vector equation. |
| Its summed coordinate `j : Fin m` | typing | Coordinate expression of matrix stochastic integration. |
| Its time integration variable `r` | typing | Integration variable. |
| Sample variable `ω` in the fields | typing | Almost-sure quantification and integration over samples. |
| `IsFilteredPreBrownianMotion.toIsPreBrownianMotion` | standing | Inherited Brownian finite-dimensional laws. |
| `IsFilteredPreBrownianMotion.adapted` | standing | Driver measurable in the chosen filtration. |
| `IsFilteredPreBrownianMotion.indep_sub` | standing | Brownian increments independent of the past. |
| Its earlier time `r` | standing | Every earlier time. |
| Its later time `u` | standing | Every later time. |
| Its ordering hypothesis `r ≤ u` | standing | Forward increments. |
| `IsPreBrownianMotion.isPreBrownianReal_coord` | ruled (docs/STOCHASTIC_PLAN.md, ST1, owner's decision of 17 December 2026) | Coordinate form of Brownian finite-dimensional distributions. |
| Its coordinate `j : Fin m` | typing | Every real Brownian coordinate. |
| `IsPreBrownianMotion.iIndepFun_coord` | ruled (docs/STOCHASTIC_PLAN.md, ST1, owner's decision of 17 December 2026) | Independent coordinate paths, source (2.2.15). |
| Upstream `IsPreBrownianReal.hasLaw` | standing | Gaussian Brownian finite-dimensional laws (2.2.2). |
| Its finite set of times `I` | standing | All finite-dimensional distributions. |
| `ElementaryGen.a` inside `itoIntegralW` | standing | Left endpoint of an elementary interval (3.1.9). |
| `ElementaryGen.b` | standing | Right endpoint. |
| `ElementaryGen.e` | standing | Real random coefficient. |
| `ElementaryGen.le_a` | standing | Interval starts after the integration start. |
| `ElementaryGen.a_le_b` | standing | Ordered endpoints. |
| `ElementaryGen.b_le` | standing | Interval ends before the integration end. |
| `ElementaryGen.measurable_e` | standing | Coefficient known at the left endpoint. |
| `ElementaryGen.bounded_e` | standing | Bounded elementary generators; truncation recovers general elementary integrands. |
| Its bound witness `C` | standing | Finite bound for the elementary coefficient. |
| Its sample variable | typing | Uniform bound on the sample space. |
| `itoIntegralW` limit witness `X` | standing | Probability limit defining the integral (3.3.1), not an external theorem hypothesis. |
| Its approximation sequence `φ` | standing | Elementary approximation in Definition 3.3.2. |
| Its tolerance `ε` | typing | Convergence-in-probability quantifier. |
| Its condition `0 < ε` | typing | Positive tolerances in that definition. |
| Its sequence index | typing | Index tending to infinity. |
| Its time and sample integration variables | typing | Squared approximation-error integrals. |

Relevant definitions are
`lean/AnalysisBase/Spec/Stochastic/ItoDiffusion.lean:55`,
`lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotionMultidim.lean:42`,
`lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean:39`,
`lean/AnalysisBase/Spec/Stochastic/ItoIntegralW.lean:62`, and
`lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:85`.

### Definition checks and junk-value checks

* **Body: PASS.** The diffusion bundle asserts the ordinary autonomous
  Lipschitz SDE with the regularity and moment properties supplied by
  Theorem 5.2.1. `timeVolume` is restricted Lebesgue measure on the indicated
  nonnegative-time interval. No target conclusion is assumed as a field.
* **Carrier/type: PASS.** States are finite-dimensional Euclidean vectors,
  noise is finite-dimensional, and the matrix has one state and one noise
  index. Nonnegative real time includes the initial-time endpoint.
* **Representative independence: PASS on the asserted domain.** The
  stochastic integral is a probability-limit representative unique almost
  surely. Changing that representative does not change `ae_eq`. Changing
  the solution by an indistinguishable admissible version does not change
  the laws or expectations in the conclusions. Arbitrary modifications
  need not preserve exact joint measurability/adaptedness, so those version
  conditions must still be checked; no invariance under inadmissible
  modifications is being asserted.
* **Characterization: PASS.** Lipschitz coefficients have linear growth.
  Joint measurability and adaptedness of their compositions with `X`,
  together with finite `E∫|X|²`, imply square-integrability of each diffusion
  integrand on every bounded interval. A.e. path continuity also makes
  the drift and diffusion bounded along each compact path segment. Thus
  the drift integral is genuine L¹ integration and the stochastic
  integrands belong to `itoClassW`. The SDE does not merely become an
  equation between zero fallbacks.
* **Arbitrary choice: PASS on this domain.** The `Classical.choose` and
  off-domain zero branch in `itoIntegralW` are not additional hypotheses:
  the elementary approximation exists for these integrands, and uniqueness
  of its probability limit makes the choice irrelevant almost surely.
  Endpoint integrals over `[s,s]` vanish, giving `X_s=x` almost surely.

Probability normalization is not missing. Even when `m=0`, the inherited
`iIndepFun_coord` implies `IsProbabilityMeasure P`, as the pinned upstream
`iIndepFun.isProbabilityMeasure` confirms: the empty finite intersection
has mass one. Thus neither a zero measure nor an infinite measure can
satisfy this bundle. The case `n=0` is the one-point state space, and
`m=0` gives a deterministic Lipschitz ODE; neither causes a false endpoint.

A later source-convention check confirmed completeness of probability
spaces on pp. 8-9, joint measurability on p. 11, and the continuous Brownian
version on p. 15. The formal statements specify the measurable versions
needed for their expressions, making completeness unnecessary. The
probability-space and admissible-filtration generalizations are justified
by the independent proof sketches below under `plan.md` section 14.
The design entry at `docs/SPEC_CHANGES.md:1462` records a pending
confirmation; it is not treated here as a person's approval.

## Independent proof, witnesses, and remaining traps

Choose a coefficient Lipschitz constant from `hX 0`; even though each
`hX y` contains an existential constant, it bounds the same fixed
coefficients. The Itô isometry and Gronwall yield
`E|X_t^x-X_t^z|² <= C(t)|x-z|²`, where `C(t)` depends on the coefficient
bound and time, never on `x,z`. Brownian increment independence makes this
proof valid for the allowed larger filtration; completeness is not used.

Given `x_k -> x`, first choose a subsequence realizing the liminf of the
expectations, then an a.e. convergent subsequence supplied by L² convergence.
Lower semicontinuity and Fatou prove the required inequality, including
infinite values. This liminf selection makes precise the informal
subsequence argument in the note/source. For bounded continuous `g`, use
dominated convergence on subsequences with the single global bound from
`hgb`. This also proves the stated setting generalizations.

The conclusions choose no constants or witnesses. They depend on
`b,σ,t,g` and the initial point through the solution law, not on the
sample-space realization. Joint measurability of the input family in the
initial point is unnecessary: the estimate compares any two of its
members, and uniqueness fixes each transition expectation.

For (b), continuity makes `g` Borel and the global bound makes `g(X_t)`
integrable under the probability law, so the real integral cannot use its
nonintegrable zero fallback. In (a), lower semicontinuity makes `g` Borel
and the nonnegative integral is legitimate without finite expectation.
There is no derivative or division in either target.

For non-vacuity, take a Wiener probability space, `b=σ=0`, and `X_t^y=y`.
Both conclusions return `g` itself. Additive Brownian motion is a
nonconstant example. These are mathematical witnesses; other existence
and example targets with `sorry` are not claimed as checked Lean witnesses.
At `t=0`, `X_0^y=y` a.e., so the endpoint is correct.

There is no hidden strong Feller assertion for merely measurable inputs.
The full bounded-continuous source claim is present; the disclosed range
convention in (a) recovers its lower-bounded claim. The hypotheses are
standard and readable. The compact-support-on-an-open-set, L-infinity
duality, and L¹ weak compactness traps do not occur. Outputs are scalar
or nonnegative extended scalar and the state is finite-dimensional, so
there is no omitted Banach-space target assumption.

## Mechanical check and verdict

`mfg.py coherence` reported `coherence: 1839 notes, 0 problems`, with only
the project-wide notice that 441 upstream declarations have no note yet.
It printed no argument-free-`Prop` warning for these statements. Direct
inspection also found no fixed proposition assumed in disguise in their
specification closure. The challenge configuration names exactly these
two targets. No source misprint affecting this lemma was found.

Verdict: PASS

The note and Lean preserve the intended source result, with the disclosed
extended-integral convention and permissible probability-space generality
justified above. No counterexample was found. This is a fidelity verdict,
not an owner's design approval or a claim that the proofs are complete.

Validation: `mfg.py audit-form` accepted this comparison. No audit record,
source file, note, challenge, or proof was modified.
