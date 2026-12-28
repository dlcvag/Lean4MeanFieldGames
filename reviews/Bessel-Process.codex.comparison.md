# Fidelity comparison (codex, 19 December 2026)

## Source reconstruction and reading order

Source: `literature/books/foundations/Oksendal2003.pdf`, bibliography key
`MR2001996`, sixth edition. Printed page numbers are used below.
Process disclosure: the initial metadata read inadvertently included the notes'
statements and embedded Lean signatures. Thus the requested blind source-first
reading order was not achieved. The reconstruction below was written from the
source PDF before opening any challenge or implementation file, but cannot be
represented as independent of that initial exposure. No other auditor's
comparison was consulted.

Standing conventions: a probability space (Omega,F,P), nonnegative deterministic
time, real Euclidean state spaces, Brownian Gaussian independent increments and
adaptation to the history filtration (pp. 10–15, 25, 34). Brownian paths use a
continuous version (p. 15). The stochastic integral uses a continuous version
(p. 33; its W extension on p. 35). Definition 3.3.2 requires jointly measurable,
adapted integrands with pathwise finite squared time integral almost surely;
Definition 4.1.1 additionally requires adapted drift with pathwise locally finite
absolute time integral. The source does not explicitly require joint
measurability of the drift. All times/horizons are universally quantified;
constants introduced as bounds are fixed independently of partition refinement.

Printed p. 49 Example 4.2.2: for every integer n>=2 and n-dimensional
Brownian motion B, let R=|B|. Then dR=sum_i (B_i/R)dB_i+(n-1)/(2R)dt.
The source does not specify the starting point in this example; Definition 2.2.1
allows any fixed x. The example invokes non-hitting of the origin to apply the
formula to the nonsmooth norm. A Brownian motion starting at zero requires the
non-hitting assertion to concern positive times, and integrability of 1/R near
zero still has to be justified. The asserted coefficients, with no free
constants, must define legitimate time and stochastic integrals. Dimension one
is explicitly excluded. The generator statement is additional content, separate
from the displayed stochastic differential equation.


## Source against note; note against Lean

`Challenges/AnalysisBase/Stochastic/BesselProcess.lean:39` exactly asserts the
single-coordinate Ito-process equation for R, with drift (n-1)/(2 norm B) and
noise coefficients B_i/norm B. The subtraction n-1 takes place in the reals;
there is no natural-subtraction issue. `hR` fixes R at every t,ω and its only
coordinate, so it leaves no independent witness or norm ambiguity.

The source permits a general starting point, whereas the note's Statement
explicitly says started at zero and the Fidelity section discloses the omitted
nonzero starts. This is a permitted restricted statement under plan.md section 7.
The generator and the identification of the radial martingale as Brownian motion
are explicitly outside the claim. The lower dimension bound n>=2 is retained.
The book's norm is the Euclidean norm, exactly `EuclideanSpace` here.

The source's sentence about never hitting the origin must be read for positive
times in the zero-start case. The note already explains this; the formal target
does not assert non-hitting at time zero. The justification below uses fixed-time
Gaussian densities, not that stronger pathwise hitting theorem. In particular,
a finite integral of Lean's zero-defined reciprocal alone would not prove the
zero set null; that separate fact must come from the Gaussian laws.

## Binder table

| Binder or hypothesis | Classification | Meaning and evidence |
|---|---|---|
| `Ω : Type*` | typing | Sample space; universe polymorphism has no mathematical content. |
| `mΩ : MeasurableSpace Ω` | standing | Ambient sigma algebra. |
| `ℱ : Filtration ℝ≥0 mΩ` | standing | Increasing history sigma algebras contained in the ambient one. |
| `P : Measure Ω` | standing | P is a probability measure by the Brownian hypotheses. |
| `n : ℕ` | source | Brownian dimension. |
| `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)` | source | The n-dimensional Brownian process. |
| `hn : 2 ≤ n` | source | Precisely the dimensional condition in Example 4.2.2. |
| `hB : IsFilteredPreBrownianMotion B ℱ P` | ruled (plan.md section 7, restricted statements) | Explicitly zero-start version, as stated and disclosed in the note. |
| `hB.toIsPreBrownianMotion` | ruled (docs/STOCHASTIC_PLAN.md, ST1, decision of 17 December 2026) | Coordinate specification of finite-dimensional Brownian motion. |
| `isPreBrownianReal_coord : ∀ i, IsPreBrownianReal (B_i-0) P` | source | Each coordinate has the real Brownian finite-dimensional laws (2.2.15). |
| Inherited `IsPreBrownianReal.hasLaw`, every coordinate and finite time set | standing | A.e. measurable coordinate finite-dimensional vectors with the Gaussian projective laws. |
| `iIndepFun_coord` | source | Mutual independence of the coordinate processes, not merely pairwise independence at one time. |
| `adapted : Adapted ℱ B` | standing | The vector B_t is ℱ_t-measurable at every time. |
| `indep_sub : ∀ s t, s ≤ t → Indep ... (ℱ s) P` | standing | The vector increment is independent of the past sigma algebra. |
| `hBm : Measurable (Function.uncurry B)` | standing | The source works with a measurable continuous Brownian version. |
| `hBc : ∀ᵐ ω, Continuous (B · ω)` | standing | Continuous version, p. 15; all times on one full-measure set. |
| `R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)` | typing | The scalar radius represented by one Euclidean coordinate. |
| `hR : ∀ t ω, R t ω 0 = norm (B t ω)` | source | The radius is the distance from the origin, for every sample and time. |
| `IsItoProcessMultidim.mem_itoClassW : ∀ i j T, v i j ∈ itoClassW ℱ P 0 T` | source | Every diffusion coordinate belongs to W on every finite horizon. |
| `itoClassW` joint measurability conjunct, for every i,j | source | Condition (i), Definition 3.1.4, retained by Definition 3.3.2. |
| `itoClassW` adaptedness conjunct, for every i,j | source | Condition (ii) prime: coefficient at time s is ℱ_s-measurable. |
| `itoClassW` a.e. finite squared lower time integral, for every i,j,T | source | Condition (iii) prime; this is pathwise local square integrability, not finite expected energy. |
| `IsItoProcessMultidim.measurable_drift : ∀ i, Measurable (uncurry (u i))` | ruled (docs/STOCHASTIC_PLAN.md, ST3, decision of 17 December 2026; docs/SPEC_CHANGES.md, 19 December 2026) | Joint drift measurability explicitly settled by the owner. |
| `IsItoProcessMultidim.adapted_drift : ∀ i, Adapted ℱ (u i)` | source | Adapted drift, Definition 4.1.1. |
| `IsItoProcessMultidim.ae_lintegral_drift_lt_top : ∀ i, ∀ᵐ ω, ∀ t, ... < ∞` | source | Locally integrable absolute drift on one full-measure set for all t. |
| `IsItoProcessMultidim.ae_eq : ∀ i t, X_i(t) =ᵐ[P] X_i(0)+∫u_i+Σ_j∫v_ij dB_j` | ruled (plan.md section 7, restricted statements; docs/SPEC_CHANGES.md, 18 December 2026, ItoProcessMultidim entry) | The disclosed fixed-time a.e. reading of the integrated equation; no assertion of simultaneous equality for arbitrary selected integral versions. |
| `ElementaryGen.a : ℝ≥0` | source | Left endpoint of an elementary cell, (3.1.9). |
| `ElementaryGen.b : ℝ≥0` | source | Right endpoint. |
| `ElementaryGen.e : Ω → ℝ` | source | Elementary coefficient. |
| `ElementaryGen.le_a : S ≤ a` | source | Cell begins in the integration interval. |
| `ElementaryGen.a_le_b : a ≤ b` | source | Ordered cell, including empty cells. |
| `ElementaryGen.b_le : b ≤ T` | source | Cell ends in the integration interval. |
| `ElementaryGen.measurable_e : Measurable[ℱ a] e` | source | Left endpoint measurability. |
| `ElementaryGen.bounded_e : ∃ C, ∀ ω, abs (e ω) ≤ C` | ruled (plan.md section 14) | Bounded generators suffice by truncation, time smoothing, and step approximation; see the independent sketch below. |
| `C` in `bounded_e` | typing | Each generator has its own finite bound, independent of ω; no common bound across all approximation indices is required. |
| `S,T` in `timeVolume`, `itoClassW`, `ElementaryGen`, and the integral | typing | Interval parameters; in these targets S=0 and T is an arbitrary nonnegative horizon. |
| `Xlim : Ω → ℝ` in `itoIntegralW` | typing | An existential probability limit, selected internally; not a hypothesis assuming the desired Ito formula. |
| `φ : ℕ → (ElementaryGen ℱ S T →₀ ℝ)` | typing | An existential sequence of finite linear combinations of elementary generators. |
| Approximation condition, every real `ε > 0` | source | Squared time error tends to zero in probability, p. 35 (3.3.1). |
| `TendstoInMeasure P (elementaryIntegral ... (φ n)) atTop Xlim` | source | The stochastic integral is the limit in probability, (3.3.1). |
| Output state coordinate `k : Fin 1` | typing | One coordinate only, so the drift and diffusion may ignore k. |
| Noise coordinate `i : Fin n` | source | All n Brownian components contribute. |
| `t`, `T`, `ω` in the output predicate | typing | Every nonnegative time and finite horizon; sample points are a.e. quantified as expanded above. |


All Ito-process field rows here are conclusions for the radial drift and
diffusion. They are not hypotheses presupposing the Bessel formula.

## Independent origin check and proof sketch

For s>0, B_s has the nondegenerate centered n-dimensional Gaussian density;
P(B_s=0)=0. Tonelli and joint measurability give a dt x P-null zero set on each
finite interval (and hence on all nonnegative time). This separately validates
ignoring the values assigned to ratios at zero, including B_0=0.

Writing B_s in law as sqrt(s) Z with standard Gaussian Z gives
E[1/norm(B_s)] = s^(-1/2) E[1/norm(Z)]. In polar coordinates the last expectation
has near-zero radial integrand proportional to r^(n-2) and Gaussian decay at
infinity, and is finite exactly for n>1. Hence
E integral_0^T 1/norm(B_s) ds = 2 c_n sqrt(T) < infinity. This gives pathwise
finite drift energy, simultaneously for all T by integer horizons. Each noise
coefficient has absolute value at most 1, including its zero convention at the
origin, so belongs to W on every horizon. Norm and zero-extended division are
Borel functions; measurability and adaptation follow from B.

For the equation, apply Ito to g_epsilon(x)=sqrt(norm(x)^2+epsilon²), epsilon>0.
Its gradient is x_i/g_epsilon and its half-Laplacian is
(n-1)/(2 g_epsilon)+epsilon²/(2 g_epsilon³). Off the null zero set these converge
to the stated coefficients. Each drift term is dominated by a constant depending
only on n times 1/norm(B_s); the preceding finite expectation allows dominated
convergence. The diffusion differences are bounded by 2 and tend to zero
dt x P-a.e.; Ito isometry gives convergence of their integrals in L2(P).
The smooth radii converge pointwise, including at the origin and t=0. Thus the
integrated identity passes to the limit at every fixed t, and all output
Ito-process fields hold. This supplies an independent justification of the
singular origin handling, not a formal substitution into fderiv of the nonsmooth
norm at zero.

The dimension restriction is essential: for a one-dimensional standard Brownian
motion the proposed drift would vanish and the martingale integral has mean
zero, whereas E|B_t|=sqrt(2t/pi)>0 for t>0. This counterexample to dropping hn
confirms that the statement has not accidentally become the false one-dimensional
formula (Tanaka's local-time term would be missing).

There are no existential constants or coefficient witnesses in the conclusion.
The auxiliary c_n depends only on n; R is uniquely fixed by hR. Null sets in the
coordinate equation may depend on t, as the note says. Standard n-dimensional
Wiener motion for any n>=2 and R=its norm witnesses satisfiability; drift and
diffusion are genuinely nonzero for positive times. A zero process cannot fake
the Brownian hypotheses. At t=0 every integrated increment is zero a.e.

## Definition audit and arbitrary choices

The definitions were read directly in
`lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotionMultidim.lean:42`,
`lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean:39`,
`lean/AnalysisBase/Spec/Stochastic/ItoProcessMultidim.lean:53`,
`lean/AnalysisBase/Spec/Stochastic/ItoIntegralW.lean:52` and `:62`, and
`lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:65`, `:85`, `:109`, `:123`, `:137`.
The tables expand every project bundle field used directly or by the stochastic
integral construction, including the boundedness hidden in elementary generators.

Brownian predicate: body PASS (coordinate laws, joint coordinate independence,
adaptation, vector increment independence); carrier PASS (finite-dimensional
Euclidean processes); representative independence PASS for admissible a.e.
versions, with the separate continuous-path requirement checked on the actual
chosen process; characterization PASS (Gaussian joint laws, not just marginal
moments); arbitrary choice PASS (none in the predicate). For zero noise dimension,
`iIndepFun` still requires P(Omega)=1 by its empty finite-family condition; it does
not allow arbitrary infinite mass. The nonzero-dimensional case also obtains
normalization from any one coordinate law.

`timeVolume`: body PASS (Lebesgue pullback through the injective NNReal inclusion,
restricted to the actual interval); carrier PASS (time in [0,infinity));
representative independence PASS (Lebesgue a.e. equality); characterization PASS
(the usual ds integral, not normalized time measure); arbitrary choice PASS
(none). Endpoint inclusion does not change the measure.

`itoClassW`: body PASS (three explicit conjuncts); carrier PASS (actual jointly
measurable adapted real processes); representative independence PASS for
admissible representatives equal dt x P-a.e., with adaptation remaining a
property of each representative; characterization PASS (Definition 3.3.2 under
the separate Brownian assumption); arbitrary choice PASS (none). The nonnegative
lower integral may be infinite, so nonintegrability cannot be hidden by a
Bochner integral returning zero. Requiring it a.e. for each finite T implies the
all-T statement on one full-measure set by intersecting the events for integer
horizons and using monotonicity. Coordinate intersections are finite.

`ElementaryGen`, `.process`, `.integral`, and `elementaryIntegral`: bodies PASS
(half-open indicators and finite sums e(B_b-B_a)); carriers PASS (bounded adapted
cells, finite real linear combinations, and L2(P) classes); representative
independence PASS in the Brownian setting (the Ito isometry makes two elementary
representations equal in L2 whenever their dt x P classes agree);
characterization PASS as bounded approximating elementary processes, not as all
of the source's elementary processes; arbitrary choice PASS in this setting.
In particular, the `MemLp` test in `.integral` is satisfied: e is bounded and the
Brownian increment has finite second moment. Its zero fallback is inactive.
The Lp representative used to evaluate a sum only matters up to P-a.e. equality.

Here is the section 14 proof sketch for the bounded-generator choice. Truncate
an adapted jointly measurable integrand, smooth in time using averages over its
past, and approximate the resulting continuous adapted functions by left-endpoint
step processes. First work on a bounded-energy localization and a finite time
interval; L2 approximation applies there. Remove truncation/localization in
probability using the a.e. finite energy. Generator intervals can be refined,
and finite sums account for each cell. The Ito isometry and the elementary
martingale maximal estimate yield Cauchy convergence of their integrals in
probability. Applying the same estimate to the difference of two approximating
sequences proves uniqueness of their probability limits up to P-a.e. equality.
This is the construction of pp. 26–28 and 35 and does not assume the Ito formula.

`itoIntegralW`: body PASS under the Brownian and W conditions (the limit exists
by the preceding construction); carrier PASS (real random variables, only used
up to a.e. equality here); representative independence PASS (the approximation
condition and uniqueness of probability limits are unchanged by admissible
dt x P-a.e. replacements); characterization PASS (the limit in (3.3.1), not just
some consistent operator); arbitrary choice PASS only at the claimed a.e. level.
It does use `Classical.choose` and returns zero if no sequence/limit exists.
For W integrands against the stipulated Brownian noise the fallback is inactive.
A different choice can change a null set separately at each horizon. The target
therefore says `∀ t, ... =ᵐ[P] ...`, not simultaneous pointwise equality for all
times with the chosen representatives. With continuous versions, equality on
rational times extends to all times; this does not assert that the raw chosen
integral functions themselves are continuous.

`IsItoProcessMultidim`: body PASS (the five displayed fields); carrier PASS
(Euclidean state and real coordinate drift/diffusion); representative independence
PASS for the fixed-time equations and admissible coefficient representatives;
characterization PASS under the separately stipulated Brownian hypothesis and
the disclosed fixed-time version convention; arbitrary choice PASS for those
fixed-time a.e. equations. Joint measurability plus the absolute lower-integral
field excludes a junk drift integral almost surely, simultaneously for all
finite horizons. No boundedness of the entire coefficient process or finite
expected drift energy is hidden in this structure.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It printed no statement-specific
warning and no argument-free Prop warning for this note. Its two failures were
that the built book edition and built status edition are out of date; it also
reported 430 upstream declarations without notes across the repository. No
related generated file was rewritten. The project predicates inspected above
are parameterized, and the integral's existential limit is a definition, not an
unproved fixed Prop premise.

The configured solution module is absent in this checkout; the target currently
has a `sorry` proof in the independent challenge. This audit checks the statement,
not an implementation, checked challenge comparison, or kernel replay. The known
compact-support, L-infinity duality and L1 weak-subsequence traps do not arise.
Euclidean finite-dimensional targets supply the required norm, completeness and
Borel structure. The mathematical hypotheses are readable as ordinary conditions
on Brownian motion, coefficients and functions, and serve the registered book.

Validation: `mfg.py audit-form` was run on this comparison with the other five.
Only the six requested comparison files were written in the repository.

Verdict: PASS
The explicitly zero-start Bessel formula is faithful, nonvacuous, and its
singular coefficients define genuine integrals for n>=2. The initial
reading-order limitation is disclosed above.
