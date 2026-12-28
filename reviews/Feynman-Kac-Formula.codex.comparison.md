# Feynman–Kac formula — independent Codex comparison

## Premises reconstructed from the source before opening the note or Lean

Source: `literature/books/foundations/Oksendal2003.pdf`, Definition 7.1.1,
pp. 116–117, the generator convention on p. 127, and Theorem 8.2.1,
pp. 145–147. This source-first record was written before opening either the
note or the challenge.

For every time-homogeneous Itô diffusion X in R^n with deterministic start
x, driven by m-dimensional Brownian motion on a probability space, b and
sigma are globally Lipschitz. E^x refers to its law from x; A is its
infinitesimal generator, identified with its differential expression on
C_c^2. For every f in C_c^2(R^n) and every continuous real q on R^n bounded
below, define v(t,x)=E^x[exp(-integral_0^t q(X_s) ds) f(X_t)], t >= 0.
Part (a) asserts partial_t v = A v - q v for t > 0 and v(0,x)=f(x).
Part (b) says that any w in C^{1,2}(R × R^n), bounded on K × R^n for
every compact time set K, that solves that equation for positive times and
has those initial data equals v at every nonnegative time and every state.
The bound may depend on K but not on the spatial state. The lower bound
for q is uniform in the state. No ellipticity is stated. The formula fixes
v uniquely from the diffusion, f and q; there are no arbitrary witnesses.
The source's A is a generator: its use outside C_c^2 must not silently be
replaced by classical spatial derivatives without checking their existence.

## Verdict and comparison

Verdict: PASS

The statement matches Theorem 8.2.1(a), and the note explicitly leaves part
(b)'s uniqueness statement to another item. This is a declared division by
the source's parts, not a weaker lemma masquerading as all of Feynman–Kac.
The citation `MR2001996` resolves to the sixth-edition Øksendal entry in
`bibliography/mfgv10_nn.bib:11622`; the supplied sixth corrected printing
was checked at printed pp. 145–147, with p. 145 (PDF page 175) also rendered.
The signs are `exp(-∫q)` and `∂_t v = Av - qv`, and compact support belongs
to the initial function `f`, exactly as in the source.

The target is
`Challenges/AnalysisBase/Stochastic/FeynmanKac.lean:36`. Its existential
`a` is constrained by `HasGeneratorAt`, whose two fields impose actual
integrability and a true limiting quotient. This does not substitute a
formal derivative of an insufficiently smooth spatial `v`. The source's
standing distinction between `A` and `L` on p. 127 is respected. The note's
additional right derivative at zero and common expectation formula are
valid and verified below. The family of solutions on one probability space
is the strong-solution realization already used in (7.1.7), not an extra
assumption of differentiability or joint regularity in the initial state.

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

## Target-specific and conclusion binders

| Binder or hypothesis | Classification | Meaning and evidence |
|---|---|---|
| `X : R^n → ℝ≥0 → Ω → R^n` | standing | Strong solutions from every deterministic initial state, (7.1.7). |
| Universal `y` in `hX : ∀ y, IsItoDiffusion (X y) ... y ...` | standing | All starting states, with the same coefficients and Brownian driver. |
| `q : R^n → ℝ` | source | Potential in Theorem 8.2.1. |
| `hq : Continuous q` | source | Continuity, exactly as printed. |
| `hqb : ∃ C, ∀ y, C ≤ q y` | source | Global lower bound, no upper bound imposed. |
| Existential `C` in `hqb` | source | May depend on `q` only; is uniform in the spatial point. |
| Universal `y` in `hqb` | source | Every point of `R^n`. |
| `v : ℝ≥0 → R^n → ℝ` | source | The function defined by (8.2.1). |
| `hv` | source | The actual expectation representation, not the desired PDE as an assumption. |
| Universal time `t` in `hv` | source | Every nonnegative time. |
| Universal state `y` in `hv` | source | Every initial state. |
| Time integration variable `s` and sample `ω` in `hv` | typing | Bound variables for the displayed path integral and expectation. |
| Universal `x` in `v 0 x = f x` | source | The initial condition (8.2.3) at every state. |
| Universal `t` in the final conjunction | ruled (plan.md, section 14) | Positive times as printed, plus the justified right derivative at zero; proof below. |
| Universal `x` in that conjunction | source | Every initial state. |
| Existential `a : ℝ` | source | Generator value `A(v(t,·))(x)`; fixed uniquely by its limit. |
| Common-value equality for `a - q x * v t x` | source | The integral expression obtained by the source's Itô/product-rule proof. |
| `HasGeneratorAt.eventually_integrable` | standing | Expectations in the generator quotient genuinely exist. |
| Internal small time in that field | standing | All sufficiently small positive times. |
| `HasGeneratorAt.tendsto` | source | Exactly the one-sided generator limit in Definition 7.3.1. |
| Internal small time in that limit | source | The positive increment tending to zero. |
| `HasDerivWithinAt` at time `t` | source | The time derivative of (8.2.2), one-sided at the added boundary. |
| Extension variable `s : ℝ` in `fun s ↦ v s.toNNReal x` | typing | Defines a real-domain function; the derivative is restricted to `[0,∞)`. |

## Generator definition and proof of the additional assertions

**`HasGeneratorAt`: body PASS; carrier/type PASS; representatives PASS;
characterization PASS; choice dependence PASS.**
`lean/AnalysisBase/Spec/Stochastic/Generator.lean:44` requires integrability
near positive time zero and convergence of the precise expectation
quotient, with the initial subtraction `f x`. The filter `𝓝[>] 0` on
nonnegative reals is nontrivial. Thus `a` is unique. The quotient is never
evaluated at a zero denominator along the limit, and the integrability
field rules out the Bochner zero fallback. Indistinguishable versions of
each process give the same expectations; changing a spatial test function
on a set that the process can hit would not be an allowed representative
change, since the functions here are pointwise functions rather than
Lebesgue-a.e. spatial classes. No `Classical.choose` defines this generator.

Write `Z_t = exp(-∫_0^t q(X_s) ds)` and choose `c ≥ 0` with `q ≥ -c`.
The path integral is finite on every finite interval: the path is continuous
and `q` is continuous, hence bounded on its compact path image. Also
`0 < Z_t ≤ exp(ct)`. Since `f` has compact support, both `Lf` and `qf`
are bounded continuous functions. In particular every expectation shown in
`hv` and the common-value conclusion is absolutely integrable.

Itô's formula and the product rule yield
`v(t,x)=f(x)+∫_0^t E^x[Z_s (Lf-qf)(X_s)] ds`. To justify this without an
upper bound on `q`, use `M_t=f(X_t)-∫_0^t Lf(X_s)ds`, a martingale bounded
on each deterministic time interval. The integrating-factor product rule
and conditional expectation replace `M_t` by `M_s` in the integrand.
The bound `∫_0^t |q(X_s)|Z_s ds ≤ 1 + 2c∫_0^t Z_s ds` supplies absolute
integrability for the exchange of expectation and time integration. The
remaining expected integrand is continuous by dominated convergence, so
this formula gives the displayed derivative for positive `t` and the right
derivative at `t=0`. It also gives the exact common-value expression in
the Lean conclusion. On `[0,∞)`, `s.toNNReal = s`; the chosen extension on
negative times cannot change that within-derivative.

For the generator assertion use the Markov property of the Lipschitz
strong solution to obtain
`E^x[v(t,X_r)] = E^x[exp(-∫_r^{t+r}q(X_s)ds) f(X_{t+r})]`.
The strong solution depends continuously on its initial state on finite
intervals in probability; continuity of `q` on compact path images and
boundedness of `Z_t f(X_t)` show that `v(t,·)` is continuous, hence
measurable. It is bounded by `exp(ct)‖f‖∞`. Consequently the expectations
in `HasGeneratorAt.eventually_integrable` exist for every increment, not
just eventually. Its quotient is the time-increment quotient plus
`E^x[G_r H_r]`, where `G_r=exp(-∫_r^{t+r}q(X_s)ds) f(X_{t+r})` is uniformly
bounded and converges a.s. to `Z_t f(X_t)`, and `H_r=(1-Z_r)/r`.

The last factor need not be uniformly bounded when `q` is unbounded above.
Here is an independent justification of the required convergence. Take
`0 ≤ χ ≤ 1`, smooth with compact support and equal to one near `x`.
The already established derivative formula applied to `χ` gives
`E[(1-Z_r χ(X_r))/r] → q(x)` because `Lχ(x)=0`.
Pointwise `H_r → q(x)`, it has a uniform lower bound for small `r`, and
`H_r ≤ (1-Z_r χ(X_r))/r`. Fatou's lemma and this upper bound force
`E[H_r] → q(x)`, whence `H_r → q(x)` in L¹. Thus
`E[G_r H_r] → q(x)v(t,x)`. This proves the claimed generator limit, with
`a = ∂_t v(t,x) + q(x)v(t,x)`, for all nonnegative times. It justifies the
endpoint extension under plan.md section 14 without imposing a new
bounded-potential or ellipticity hypothesis.

## Vacuity, dependencies, and the source proof gap

Standard Brownian motion (`b=0, σ=I`), any compactly supported smooth `f`,
and `q=0` give the heat-semigroup case, so the hypotheses are satisfiable.
Constant `q` also gives the ordinary exponential weight, checking its sign.
For zero noise the formula is the integrating-factor chain rule along a
Lipschitz deterministic flow. For zero state dimension it is
`v(t)=exp(-tq)f`, with spatial generator zero. These are mathematical
witnesses; no new compiled Lean witness is claimed.

The conclusion's `a` may depend on `t,x,b,σ,f,q` and the resulting diffusion
law; it cannot depend on an unrelated choice, since the generator limit is
unique. `hv` fixes `v` at every pair `(t,y)`. The realization of the family
on a common probability space changes no result because pathwise uniqueness
fixes each solution law. The lower bound for `q` and the Lipschitz constants
are proof bounds, never arbitrary witnesses used to weaken the PDE.

The note correctly identifies the source proof's unqualified bounded-
convergence step on p. 146 as needing repair for unbounded `q`. The proof
above supplies that repair under precisely the printed assumptions. This is
a proof issue, not a counterexample to the audited statement. The existing
`paper_registry/misprints/Oksendal2003.md` does not yet list that observation;
it should be recorded there by the statement-maintenance work under the
project's source-error rule. Only this requested comparison was edited in
this audit. The note's sentence `1-Z_t ≤ 1` is true even for negative `q`,
but an absolute-integrability bound needs the `2c` term supplied above.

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
