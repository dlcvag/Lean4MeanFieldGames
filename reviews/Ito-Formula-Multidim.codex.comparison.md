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

Printed pp. 44, 48–49, Definition 4.1.1, system (4.2.1), and Theorem 4.2.1:
for any finite state, noise, and output dimensions n,m,p, let B be m-dimensional
Brownian motion and dX_i=u_i dt+sum_l v_il dB_l. Every u_i and v_il meets the
conditions of Definition 4.1.1; all finite horizons are allowed. For every C2 map
g:[0,infinity) x R^n -> R^p, Y=g(t,X) is Ito. For each k, drift is g_t,k plus
sum_i g_i,k u_i plus one half sum_i,j,l g_ij,k v_il v_jl; noise coefficient
in direction l is sum_i g_i,k v_il. There is no boundedness hypothesis on g or
its derivatives in the theorem. The coefficients are determined, not existential
choices. Brownian coordinates must be jointly independent, not merely each
individually Brownian. Boundary time zero means right regularity in time.


## Source against note; note against Lean

The note's component formula matches the actual challenge at
`Challenges/AnalysisBase/Stochastic/ItoFormulaMultidim.lean:47`. Differentiating
first in e_i and then e_j gives the displayed Hessian term; C2 regularity makes
the order immaterial. The contraction is sum_i,j,l g_ij,k v_il v_jl, with the
factor 1/2 on the whole contraction. The diffusion is sum_i g_i,k v_il. There is
no missing cross-coordinate term, transpose error, or extraneous factor 2.
The time derivative is within [0,infinity), which handles t=0 correctly. The
conclusion is the full Ito-process predicate, including integrability and the
integrated equation, not just a formal identity of differential symbols.

The additional regularity of X is covered by the owner's ST4 decision in
`docs/STOCHASTIC_PLAN.md`; joint drift measurability is ST3, also clarified in
`docs/SPEC_CHANGES.md` on 19 December 2026. A prior pending-design disclaimer in
the note does not erase these recorded decisions. The specific selected
stochastic integrals give a.e. equality for each t, as the Statement explicitly
says. This is the disclosed representative convention; the conclusion does not
establish continuous versions of the selected integral functions. Nor does it
claim the more general C1-in-time/C2-in-space variant of the source remark.

The filtration is not required complete or right-continuous. These are not
missing assumptions for this finite-horizon formula: the given continuous
adapted processes and jointly measurable coefficients can be treated on the
completed history, and the elementary approximation and probability limits
agree a.e. with those for the stated filtration. Past-vector independence is
strong enough for all conditional moment calculations. The source's formulation
with Brownian martingales in a larger filtration has this property for a
continuous Brownian version: its pathwise quadratic covariations are deterministic,
and the exponential-martingale characterization gives conditional Gaussian
increments independent of the past. This checks that the bundle is not hiding
an unrelated constraint on the source's admissible Brownian drivers.

## Binder table

| Binder or hypothesis | Classification | Meaning and evidence |
|---|---|---|
| `Ω : Type*` | typing | Sample space; universe polymorphism has no mathematical content. |
| `mΩ : MeasurableSpace Ω` | standing | Ambient sigma algebra. |
| `ℱ : Filtration ℝ≥0 mΩ` | standing | Increasing history sigma algebras contained in the ambient one. |
| `P : Measure Ω` | standing | P is a probability measure by the Brownian hypotheses. |
| `n : ℕ` | typing | Finite state dimension; zero is the empty-coordinate deterministic case. |
| `m : ℕ` | typing | Finite noise dimension; zero gives an ordinary integral equation. |
| `p : ℕ` | typing | Finite output dimension; zero is an empty conclusion, without restricting positive dimensions. |
| `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)` | source | m-dimensional Brownian driving noise. |
| `X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)` | source | n-dimensional Ito process. |
| `u : Fin n → ℝ≥0 → Ω → ℝ` | source | Coordinate drifts. |
| `v : Fin n → Fin m → ℝ≥0 → Ω → ℝ` | source | State-by-noise diffusion matrix. |
| `hB : IsFilteredPreBrownianMotion B ℱ P` | standing | Brownian motion for this filtration, started at zero; continuity is supplied separately. |
| `hB.toIsPreBrownianMotion` | ruled (docs/STOCHASTIC_PLAN.md, ST1, decision of 17 December 2026) | Coordinate specification of finite-dimensional Brownian motion. |
| `isPreBrownianReal_coord : ∀ i, IsPreBrownianReal (B_i-0) P` | source | Each coordinate has the real Brownian finite-dimensional laws (2.2.15). |
| Inherited `IsPreBrownianReal.hasLaw`, every coordinate and finite time set | standing | A.e. measurable coordinate finite-dimensional vectors with the Gaussian projective laws. |
| `iIndepFun_coord` | source | Mutual independence of the coordinate processes, not merely pairwise independence at one time. |
| `adapted : Adapted ℱ B` | standing | The vector B_t is ℱ_t-measurable at every time. |
| `indep_sub : ∀ s t, s ≤ t → Indep ... (ℱ s) P` | standing | The vector increment is independent of the past sigma algebra. |
| `hBm : Measurable (Function.uncurry B)` | standing | The source works with a measurable continuous Brownian version. |
| `hBc : ∀ᵐ ω, Continuous (B · ω)` | standing | Continuous version, p. 15; all times on one full-measure set. |
| `hX : IsItoProcessMultidim X u v B ℱ P` | source | The input Ito equation (4.2.1); expanded below. |
| `hXm : Measurable (Function.uncurry X)` | ruled (docs/STOCHASTIC_PLAN.md, ST4, decision of 17 December 2026) | Joint measurability of the chosen state process. |
| `hXa : Adapted ℱ X` | ruled (docs/STOCHASTIC_PLAN.md, ST4, decision of 17 December 2026) | Adapted state, including the initial value. |
| `hXc : ∀ᵐ ω, Continuous (X · ω)` | ruled (docs/STOCHASTIC_PLAN.md, ST4, decision of 17 December 2026) | Continuous version on one full-measure event. |
| `g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)` | typing | Vector-valued g with an irrelevant extension to negative time. |
| `hg : ContDiffOn ℝ 2 (uncurry g) (Ici 0 ×ˢ univ)` | source | Exactly the C2-on-half-space hypothesis of Theorem 4.2.1. |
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
| `k`, `i`, `j`, `l` in the output coefficients | typing | Output, state, state, and noise indices respectively; all finite sums range over the full indicated Fin type. |
| `t`, `ω`, derivative variables `r`, `y` | typing | Nonnegative process time and sample point; r is constrained to Ici 0, y ranges over all state space. |


The Ito-process field rows apply independently to the input hX and the output
predicate with the displayed transformed coefficients. The output fields are
conclusions, not additional assumptions.

## Independent proof sketch, dependency, and non-vacuity

On each compact time/path range, derivatives of g through order two are bounded.
Use localization to bound the state range and the pathwise L1 drift/L2 diffusion
energies. For bounded elementary coefficients, second-order Taylor expansion,
centered diagonal Brownian variation, and vanishing off-diagonal covariations
give the formula. The covariance of coordinate increments is δ_il times the
cell length by the joint Brownian laws. Time/noise mixed terms vanish. Approximate
the localized coefficients by elementary ones and pass to limits in probability;
then remove localization. Apply the scalar result to each output coordinate.
The zero-noise case is the ordinary chain rule for an absolutely continuous
path, the zero-state case the fundamental theorem of calculus in time, and
zero output dimension is empty. These harmless extensions to natural-number
dimensions are justified under plan.md section 14 without weakening any
positive-dimensional theorem.

For integrability of the output, on every continuous path the derivatives are
bounded on [0,T] times the compact image of X. The transformed diffusion has
finite squared time integral by finite-dimensional Cauchy–Schwarz and the input
W fields. The transformed drift has finite absolute time integral by the input
drift bound and |v_il v_jl| ≤ (v_il²+v_jl²)/2. Continuity of the derivatives,
measurability and adaptation of X,u,v give the other output fields. No junk
spatial `fderiv` is used because for each t>=0 the entire spatial slice is C2;
`derivWithin` is the actual one-sided derivative at zero, with unique derivative
on the half-line. The values of g at negative time cannot affect any coefficient.

All coefficients in the conclusion are explicit functions of g,X,u,v. There is
no existential constant; localization bounds may depend on the path and horizon
only inside the proof. A.e. exceptional sets may depend on t and component k,
which is exactly the stated quantifier order. To witness non-vacuity, take a
standard multidimensional Wiener space with its history filtration, X=B, u=0,
v the identity, and a polynomial g (for instance squared norm). The elementary
integral of 1 in coordinate l is B_l(t)-B_l(0), so this is a valid input Ito
process. The lack of its implementation in this checkout is not evidence that
the hypotheses are contradictory.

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
The full transformation formula and all coordinate integrability claims match
the source under the recorded regularity rulings and stated version convention.
The initial reading-order limitation is disclosed above.
