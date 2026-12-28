# Fidelity comparison: Linear-SDE

Auditor: codex. Date: 2026-12-19.

## Source premises reconstructed before reading the note or Lean

Source inspected: `literature/books/foundations/Oksendal2003.pdf`, Chapter 5,
with the conventions in Sections 2.2, 3.3 and Definition 4.1.1. The source
works on a complete probability space; time ranges over the nonnegative
reals. Brownian motion is real, starts at zero, has continuous paths (a
continuous version), independent centered Gaussian increments of variance
the elapsed time, and is compatible with the filtration used for integration.
Stochastic integrals denote continuous versions. Ito processes have adapted
measurable coefficients, locally pathwise integrable drift and locally
pathwise square-integrable diffusion; their equations hold almost surely.
These source premises were written before opening the audited notes,
implementation files, or challenges. No other auditor's comparison was read.

Example 5.1.3, pp. 68-69, (5.1.9)-(5.1.12): a two-dimensional circuit
model with constant matrix A, constant vector K, deterministic forcing H(t),
and scalar Brownian motion satisfies dX = (AX+H)dt + K dB. The source derives
exp(-At)X(t)-X(0) = integral_0^t exp(-As)H(s) ds
+ integral_0^t exp(-As)K dB(s), and then
X(t) = exp(At)[X(0)+exp(-At)K B(t)
+ integral_0^t exp(-As)(H(s)+AK B(s)) ds].
These are identities for every nonnegative time, almost surely, for a solution
of the equation. It explains the exponential for a general n by n matrix;
the displayed application is dimension two. Matrix products act on column
vectors, and A commutes with exp(-At). The forcing is deterministic and must
be locally integrable for the drift equation. No initial-data independence
is needed merely to identify a solution already given. A different dimension,
random forcing, or additional continuity assumption must be accounted for.

## Source against note; note against Lean

`MR2001996` in the bibliography matches the local sixth-edition PDF. Both
identities on printed p. 69 were checked visually as well as in the text layer.
Their matrix order and the plus sign in front of the AKB term agree with the
note and with `Challenges/AnalysisBase/Stochastic/LinearSDE.lean:47` and :67.
The variable of integration in H and B is s. The initial value is X(0), not
an independently selected constant. There is no change from scalar driving
noise to independent vector noise: B has exactly one coordinate.

The note discloses the extension from the displayed two-dimensional circuit
matrix to arbitrary finite dimension and arbitrary constant real A and K.
This is justified under plan.md section 14 by the integrating-factor argument
below, in concrete Euclidean spaces; no abstract infinite-dimensional matrix
exponential or geometry is smuggled in. H remains deterministic. Its required
measurability and local integrability follow from the bundled drift assumptions,
not from the totalized value of its time integral. No continuity of H is imposed.
The source's random initial state is admitted only through the given solution
X; no independent-data assumption is needed for an identity of an existing
solution.

The prose and Lean both say for each t, almost surely. For the first equation
this is the right formulation with the interval-wise `itoIntegralW` choice.
It is compatible with the source's simultaneous-time convention after replacing
that integral by a continuous version. For the second equation all terms have
continuous paths, so dense-time equality gives a common full-probability event
for all t as well. Finite coordinates can always be intersected without loss.
Thus this is not a weak one-coordinate substitute for the matrix identity.

## Binder and bundle-field inventory

All rows apply to both target signatures. The fields of the nested stochastic
integral construction are listed as well as the immediate hypotheses.

| Binder or hypothesis | Classification | Meaning and check |
|---|---|---|
| `Ω : Type*` | standing | Arbitrary sample space. |
| `mΩ : MeasurableSpace Ω` | typing | Encodes the source sigma-algebra. |
| `P : Measure Ω` | ruled (plan.md section 14) | General measure-space representation; the Brownian law forces probability mass one. Completeness is not needed; justification below. |
| `B` with nonnegative real time and real values (or `EuclideanSpace ℝ (Fin 1)`) | source | One standard real Brownian driver; the vector representation has exactly one coordinate. |
| `n : ℕ` | ruled (plan.md section 14) | General finite Euclidean dimension; proof sketch below includes the circuit case. |
| `ℱ : Filtration ℝ≥0 mΩ` | standing | Increasing sigma-algebras contained in the ambient one. |
| `hB : IsFilteredPreBrownianMotion B ℱ P` (vector case, dimension one) | standing | Same single Brownian driver in coordinate notation. |
| `hB.toIsPreBrownianMotion` | ruled (docs/STOCHASTIC_PLAN.md, section 0, ST1, owner decision of 17 December 2026) | Coordinate characterization of the Brownian law. |
| `IsPreBrownianMotion.isPreBrownianReal_coord`, every coordinate | source | Each coordinate minus its starting value has the real Brownian finite-dimensional laws; starting value is zero. |
| `IsPreBrownianMotion.iIndepFun_coord` | ruled (docs/STOCHASTIC_PLAN.md, section 0, ST1, owner decision of 17 December 2026) | Independence of coordinate paths; for one coordinate this adds no restriction. |
| `IsFilteredPreBrownianMotion.adapted` | standing | Vector B is adapted. |
| `IsFilteredPreBrownianMotion.indep_sub`, all s ≤ t | standing | Vector increments independent of ℱ(s); identical to scalar independence in dimension one. |
| `hBm : Measurable (Function.uncurry B)` | standing | Jointly measurable Brownian version. |
| `hBc : ∀ᵐ ω, Continuous (B · ω)` | standing | The source's continuous-version convention. |
| `A : Matrix (Fin n) (Fin n) ℝ` | ruled (plan.md section 14) | Arbitrary constant matrix, rather than only the circuit matrix; justification below. |
| `H : ℝ≥0 → Fin n → ℝ` | ruled (plan.md section 14) | Arbitrary deterministic forcing; admissibility follows from the solution assumptions. |
| `K : Fin n → ℝ` | ruled (plan.md section 14) | Arbitrary constant vector multiplying the one scalar Brownian motion. |
| `X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)` | source | Given solution path. |
| `hX : IsItoProcessMultidim X (AX+H) K B ℱ P` | source | Integrated form of (5.1.9). |
| `hX.mem_itoClassW`, every i,j,T | source | Each diffusion coefficient in W on every finite interval. |
| `hX.measurable_drift`, every i | ruled (docs/STOCHASTIC_PLAN.md, section 0, ST3, owner decision of 17 December 2026) | Jointly measurable drift. |
| `hX.adapted_drift`, every i | source | Adapted drift from Definition 4.1.1 and Section 4.2. |
| `hX.ae_lintegral_drift_lt_top`, every i and a.e. ω for all t | source | Genuine local absolute integrability of each drift coordinate. |
| `hX.ae_eq`, every i and t | source | X(t)=X(0)+drift integral+stochastic integral coordinatewise. |
| `hXm : Measurable (Function.uncurry X)` | ruled (docs/STOCHASTIC_PLAN.md, section 0, ST4, owner decision of 17 December 2026) | Jointly measurable process in the general Ito formula. |
| `hXa : Adapted ℱ X` | ruled (docs/STOCHASTIC_PLAN.md, section 0, ST4, owner decision of 17 December 2026) | Adapted solution in the same formula. |
| `hXc : ∀ᵐ ω, Continuous (X · ω)` | ruled (docs/STOCHASTIC_PLAN.md, section 0, ST4, owner decision of 17 December 2026) | Continuous solution version. |
| `t : ℝ≥0` | source | Arbitrary time of either identity, including zero. |
| `i : Fin n` | typing | Arbitrary output coordinate of the vector identity. |
| Sample variable ω in the a.e. equality | source | Exceptional event may depend on the fixed time; continuous versions give the source convention. |
| Matrix sum indices j,k,l | typing | Finite sums expressing the source's ordered matrix-vector products. |
| `itoClassW`: joint measurability of its integrand f | source | Condition (i) retained in Definition 3.3.2. |
| `itoClassW`: adaptedness of f | source | Condition (ii)' of Section 3.3. |
| `itoClassW`: a.s. finiteness of the lower integral of f² on [S,T] | source | Condition (iii)'; cannot be satisfied through the zero convention for a divergent Bochner integral. |
| `ElementaryGen.a : ℝ≥0` | source | Left endpoint of an elementary interval. |
| `ElementaryGen.b : ℝ≥0` | source | Right endpoint of an elementary interval. |
| `ElementaryGen.e : Ω → ℝ` | source | Elementary coefficient. |
| `ElementaryGen.le_a : S ≤ a` | source | Interval lies after S. |
| `ElementaryGen.a_le_b : a ≤ b` | source | Ordered interval, including harmless empty intervals. |
| `ElementaryGen.b_le : b ≤ T` | source | Interval lies before T. |
| `ElementaryGen.measurable_e` | source | Coefficient known at the left endpoint. |
| `ElementaryGen.bounded_e : ∃ C, ∀ ω, abs(e ω) ≤ C` | source | Bounded elementary approximants used in the construction of Section 3.1; C may depend on the generator. |
| `itoIntegralW` witnesses X and φ, approximation index k, ε > 0 | source | Existence of a sequence of elementary approximants and its limit in probability, (3.3.1); these are internal existential witnesses, not assumptions of the headline theorem. |
| Local integration variables s, sample variables ω, interval endpoints S,T and finite-sum indices | typing | Bound variables for the stated integrals and coordinate sums; endpoints in applications are 0 and the stated time. |

## Definitions: five separate checks

The relevant project definitions were inspected in
`lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotionMultidim.lean:42`,
`lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean:39`,
`lean/AnalysisBase/Spec/Stochastic/ItoProcessMultidim.lean:53`,
`lean/AnalysisBase/Spec/Stochastic/ItoIntegralW.lean:52` and :62, and
`lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:64` and :85.

**Bodies: PASS.** The Brownian bundle requires coordinate Brownian laws,
coordinate-process independence, adaptedness and independence from the past.
With one coordinate it is precisely the scalar driver. The Ito bundle requires
jointly measurable adapted drift, finite lower integrals of its absolute value,
W diffusion integrands, and the stated integral equation. `timeVolume 0 t`
is ordinary Lebesgue measure on [0,t] on the nonnegative axis. The square
matrix exponential is `NormedSpace.exp` in the real matrix algebra, the
convergent power series from the source; it is not entrywise scalar exp.

**Carriers/types: PASS.** X has n real Euclidean coordinates, B has one, A is
square, K has n entries, and all products are dimensionally consistent. When
n=0 there is no output coordinate i, so that instance is vacuous as a
zero-dimensional vector identity should be; it does not make the positive-
dimensional theorem vacuous. The Brownian law itself has dimension one even
then and forces P to be a probability measure.

**Representative independence: PASS in the stated a.e. sense.** Elementary
integrals are L² classes; probability limits are unique a.e. Both targets
use fixed-time a.e. equality, so arbitrary choices of representatives do not
alter them. Continuous solution versions and continuous integral versions
upgrade the identities as discussed above; no claim about every sample point
of a selected L² representative is made.

**Characterization: PASS on the stated domain.** The W integral is defined
by convergence in probability of elementary integrals with squared time-error
converging in probability, as in (3.3.1). On a finite interval, truncate and
localize square integrals, approximate adapted processes by past step averages,
and use the Ito isometry. This gives precisely the usual Ito integral and
its a.e. uniqueness. In the actual explicit stochastic integral the integrand
exp(-sA)K is deterministic, continuous and bounded on [0,t], making its W
membership immediate. The bundle assumes the original SDE, not either
integrating-factor identity to be proved.

**Arbitrary choice: PASS for these conclusions.** `itoIntegralW` has a
`Classical.choose` branch and a zero fallback. The preceding existence argument
excludes the fallback; uniqueness makes the choice immaterial a.e. The
bounded elementary coefficients and finite Brownian second moments likewise
exclude the zero fallback in `ElementaryGen.integral`. Matrix exp on a finite
real matrix algebra converges for every A, so the power series has no junk
value here. Genuine drift integrability is checked next.

## Integrability and the finite-dimensional generalization

Write u=AX+H. On a probability-one event, every coordinate of u is locally
absolutely integrable and X has continuous paths. Since P has mass one,
choose one such path ω. On each [0,t], AX(·,ω) is continuous and integrable;
therefore H=u(·,ω)-AX(·,ω) is integrable. Measurability also follows from the
jointly measurable drift and X by taking a section at a sample point. H is
deterministic, so this is a property of H itself, not just of one random
version. No estimate assumes integrability merely because an integral is
written down. Consequently exp(-sA)H(s) is integrable on [0,t], and
exp(-sA)AK B(s,ω) is integrable on continuous Brownian paths.

For arbitrary finite n, put E(s)=exp(-sA). The matrix series gives
E'=-EA=-AE and exp(tA)E(t)=I. Apply the finite-dimensional Ito product rule:
d(E X)=E H dt+E K dB, since E is deterministic of finite variation and its
cross variation with X is zero. Integrating gives the first identity. Applying
integration by parts to E(s)K and the scalar B gives
integral E K dB = E(t)K B(t)-K B(0)+integral E A K B ds.
The B(0) term is zero a.s. Add the integrable H term and multiply by exp(tA).
This gives exactly the second formula, with the displayed matrix order and
positive sign of AKB. These steps use no special circuit entry, positivity of
physical constants, invertibility of A, or smoothness of H. They justify the
plan.md section 14 generalization rather than merely alleging it is harmless.

The probability-space generalization is also legitimate: completion preserves
Gaussian laws and probabilities, elementary integrals, limits in probability
and a.e. identities. The same proof descends to an uncompleted space with the
explicit measurability assumptions. This is useful for arbitrary given SDE
models and retains the concrete finite-dimensional setting.

## Non-vacuity, witnesses and target strength

On canonical Wiener space, for any n>0 take A=0, H=0, any constant K and
X(t)=x₀+K B(t). This satisfies all the bundled assumptions and both conclusions;
K≠0 gives a nontrivial noisy example. Taking K=0, H=0 and any A gives the
ordinary matrix-exponential solution. Thus no structure hides an impossible
assumption. The time-zero identity reduces to X(0)=X(0), with all time
integrals zero for the genuine zero interval.

The conclusions contain no existential constants or coefficient witnesses.
The a.e. events may depend on the given data and on t; finite i can be combined.
The continuous-version argument removes dependence on t when that reading is
wanted. A chosen good path in the integrability argument is proof-internal,
not an arbitrary value affecting H or either conclusion. Both full source
identities are present, including the initial term and the stochastic part;
the theorem does not claim existence without an X assumption. All hypotheses
have familiar mathematical meanings. The four named compact-support, duality,
target-space and weak-compactness traps do not arise, and no derivative at a
nondifferentiability point or divergent integral is used.

Verdict: PASS
The note and Lean give the two source identities with correct products,
quantifiers and genuine integrals. The disclosed general finite-dimensional
constant-coefficient setting is justified by the proof sketch above.

## Mechanical checks and scope of verdict

`mfg.py coherence` was run without `--write`. It printed no statement-specific
warnings and no warning about a zero-argument `Prop` in these declarations'
closures. Its two failures were the already out-of-date built book and status
editions; it also reported 430 upstream declarations without notes project-wide.
These are not hypotheses of this theorem and were not repaired during this audit.
The local specification closure was inspected directly, including nested fields.
There is no assumed proposition that simply restates the target.

This is a fidelity verdict on the statements, not a proof or implementation
certification. In this checkout these declarations are present in challenges
with `sorry`; the configured production modules are absent, and the production
export does not contain them. No compilation, audit recording, approval,
review record, or commit was performed. No other comparison was consulted.
The comparison was checked with `mfg.py audit-form`.
