# Fidelity comparison: Geometric-Brownian-Motion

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

Example 5.1.1, pp. 66-67, (5.1.3)-(5.1.5): for constant real r and alpha,
and given initial population N0, solve dN = r N dt + alpha N dB.
The logarithmic derivation uses positive N and N0. Its explicit result is
N(t) = N0 exp((r-alpha^2/2)t + alpha B(t)), for every t >= 0 almost surely.
The later expectation remark explicitly permits random N0 independent of B;
thus deterministic initial data are a specialization to identify explicitly.
The exponential also makes sense for zero and negative deterministic data;
this extension requires checking, rather than inheriting the logarithmic proof.
Existence and identification of solutions are the mathematical claims to compare;
no extra path regularity of coefficients beyond the Ito setting is printed here.

## Source against note; note against Lean

The cited source is the sixth edition, checked against `bibliography/mfgv10_nn.bib`
(entry `MR2001996`); the held PDF is its corrected printing. The formula,
coefficients, factor 1/2, sign and mean in Example 5.1.1 agree with the note.
The source's Remark permits random independent initial data and states
E[N(t)] = E[N₀] exp(rt). The note explicitly
separates construction, the mean, and identification in the solution class of
Theorem 5.2.1, rather than silently presenting a deterministic positive case
as the entire result. Theorem 5.2.1, p. 70, was also checked: it requires
square-integrable initial data independent of Brownian history, continuous
adapted solutions, and finite E integral |X|². Its growth and Lipschitz bounds
hold for rx and alpha x, with constants depending only on abs(r), abs(alpha).

The three signatures are at
`Challenges/AnalysisBase/Stochastic/GeometricBrownianMotion.lean:49`, :61 and :74.
They match the three prose clauses. In particular the actual source says
`Measurable[ℱ 0] N₀` and `Measurable[ℱ 0] Z`. The generated note and export
pretty-print these as `Measurable N₀` and `Measurable Z`, suppressing the
sigma-algebra argument. Those displays must not be read as weakening the
explicit challenge binders. If only ambient measurability were required,
N₀ = B(1), r = alpha = 0 on Wiener space would give the non-adapted process
N(t) = B(1), a counterexample. That is not the challenge as written.

Allowing arbitrary real-valued time-zero initial data, rather than only positive
data, is legitimate: apply Ito to G(t,x) = exp((r-alpha²/2)t+alpha x), then
multiply by the time-zero measurable factor. Truncating that factor proves the
stochastic-integral multiplication rule without any moment assumption in clause
1. On compact time intervals, continuity makes each resulting path bounded.
The initial value is N₀ a.s. because B(0)=0 a.s. Negative and zero N₀ cause
no division by N and no logarithm of N. This is a checked generalization under
plan.md section 14, useful for the scalar linear SDE, and disclosed in Fidelity.

The uniqueness clause is expressly in the Theorem 5.2.1 class, not a claim that
finite second moment is necessary for every possible notion of solution. Its
nonnegative T includes T=0, where it is just the initial equation. A larger
compatible filtration than the natural augmented filtration is harmless:
independence of future increments and adaptedness suffice for the usual
Ito-isometry/Gronwall uniqueness argument, and time-zero data are independent
of the Brownian future. Alternatively an integrating factor gives the same
identity directly. There is no unannounced stronger integrability hypothesis. The bundle asks
joint measurability and adaptedness of X for all nonnegative times even though
the equation is posed on [0,T]. The owner's decision in
`docs/SPEC_CHANGES.md`, 19 December 2026, explicitly retains those fields:
extending a solution by X(min(t,T)) adds no restriction to its behavior on
[0,T]. This does not impose any equation or continuity requirement after T.

## Binder and bundle-field inventory

Rows shared by clauses have the same meaning in each occurrence; clause numbers
refer to the three theorem signatures in their displayed order. Structure fields
of a conclusion are listed as obligations, not as hidden premises.

| Binder or hypothesis | Classification | Meaning and check |
|---|---|---|
| `Ω : Type*` | standing | Arbitrary sample space. |
| `mΩ : MeasurableSpace Ω` | typing | Encodes the source sigma-algebra. |
| `P : Measure Ω` | ruled (plan.md section 14) | General measure-space representation; the Brownian law forces probability mass one. Completeness is not needed; justification below. |
| `B` with nonnegative real time and real values (or `EuclideanSpace ℝ (Fin 1)`) | source | One standard real Brownian driver; the vector representation has exactly one coordinate. |
| `ℱ : Filtration ℝ≥0 mΩ` | standing | Increasing sigma-algebras contained in the ambient one, as in Sections 3.1 and 3.3. |
| `hB : IsFilteredPreBrownianReal B ℱ P` (scalar case) | standing | Brownian motion compatible with the filtration. |
| `hB.toIsPreBrownianReal.hasLaw`, every finite set of times | source | Joint centered Gaussian laws with covariance min(s,t); includes the zero-time law. |
| `hB.adapted`, every time | standing | Each B(t) is measurable for ℱ(t). |
| `hB.indep_sub`, every s,t with s ≤ t | standing | Future increments independent of the past sigma-algebra, Section 2.2 after (2.2.11). |
| `hBm : Measurable (Function.uncurry B)` | standing | Jointly measurable Brownian version used for stochastic integration. |
| `hBc : ∀ᵐ ω, Continuous (B · ω)` | standing | The source's continuous-version convention. |
| `hB : IsFilteredPreBrownianMotion B ℱ P` (vector case, dimension one) | standing | Same single Brownian driver in coordinate notation. |
| `hB.toIsPreBrownianMotion` | ruled (docs/STOCHASTIC_PLAN.md, section 0, ST1, owner decision of 17 December 2026) | Coordinate characterization of the Brownian law. |
| `IsPreBrownianMotion.isPreBrownianReal_coord`, every coordinate | source | Each coordinate minus its starting value has the real Brownian finite-dimensional laws; starting value is zero. |
| `IsPreBrownianMotion.iIndepFun_coord` | ruled (docs/STOCHASTIC_PLAN.md, section 0, ST1, owner decision of 17 December 2026) | Independence of coordinate paths; for one coordinate this adds no restriction. |
| `IsFilteredPreBrownianMotion.adapted` | standing | Vector B is adapted. |
| `IsFilteredPreBrownianMotion.indep_sub`, all s ≤ t | standing | Vector increments independent of ℱ(s); identical to scalar independence in dimension one. |
| `r : ℝ` | source | Constant drift parameter in all three clauses. |
| `α : ℝ` | source | Constant noise amplitude; zero is allowed. |
| `N₀ : Ω → ℝ` | ruled (plan.md section 14) | Random signed initial factor; extension justified above and disclosed in Fidelity. |
| `hN₀ : Measurable[ℱ 0] N₀`, clause 1 | standing | Initial value is known at time zero. |
| `hN₀ : Integrable N₀ P`, clause 2 | standing | Makes the finite expectation in the Remark meaningful. |
| `N : ℝ≥0 → Ω → ℝ`, clauses 1 and 2 | source | Population process. |
| `hN : ∀ t ω, N t ω = N₀ ω * exp(...)` | source | Explicit formula (5.1.5), not the SDE conclusion being assumed. |
| `hB : IsPreBrownianReal B P`, clause 2, with field `hasLaw` for every finite time set | source | Only Gaussian laws are needed for the source's expectation identity. |
| `t : ℝ≥0`, clause 2 | source | Arbitrary fixed time of expectation. |
| `hind : IndepFun N₀ (B t) P` | source | Precisely the independence in the Remark. |
| `T : ℝ≥0`, clause 3 | source | Finite horizon of Theorem 5.2.1, with harmless zero-time case. |
| `Z : Ω → EuclideanSpace ℝ (Fin 1)` | source | Initial random vector, one real coordinate. |
| `hZ : Measurable[ℱ 0] Z` | standing | Initial measurability in the solution filtration. |
| `hZ2 : ∫⁻ ω, ‖Z ω‖ₑ² < ∞` | source | Finite second moment in Theorem 5.2.1. |
| `X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)` | source | Any solution being identified. |
| `hX : IsSDESolution X (r·) (α·) Z B ℱ P T` | source | SDE (5.1.3) in the explicitly named Theorem 5.2.1 class. |
| `IsSDESolution.measurable` | ruled (docs/SPEC_CHANGES.md, 19 December 2026; docs/STOCHASTIC_PLAN.md, ST4) | Jointly measurable version, globally in time by the recorded extension convention. |
| `IsSDESolution.adapted` | ruled (docs/SPEC_CHANGES.md, 19 December 2026) | Property (5.2.4), with compatible filtration and global-time extension as explained above. |
| `IsSDESolution.ae_continuousOn` | source | Continuous solution on [0,T]. |
| `IsSDESolution.lintegral_sq_lt_top` | source | Condition (5.2.5). |
| `IsSDESolution.measurable_drift` | ruled (docs/STOCHASTIC_PLAN.md, section 0, ST3, owner decision of 17 December 2026) | Measurable drift; also follows from the linear coefficient here. |
| `IsSDESolution.adapted_drift` | standing | Required for the Ito drift; follows from adapted X here. |
| `IsSDESolution.ae_lintegral_drift_lt_top` | standing | Genuine local absolute integrability; rules out junk drift integrals. |
| `IsSDESolution.mem_itoClassW`, every i,j | standing | Genuine stochastic integrands; both coordinate index types are Fin 1. |
| `IsSDESolution.ae_eq`, every t ≤ T and i | source | Integrated SDE with initial Z. |
| Conclusion sample point ω and times t ≤ T | source | One probability-one event for every time on [0,T]. |
| `IsContinuousItoProcess.toIsItoProcess` | source | Integrated equation (4.1.3). This is a conclusion where the continuous-Ito bundle occurs. |
| `IsContinuousItoProcess.measurable` | ruled (docs/STOCHASTIC_PLAN.md, section 0, ST4, owner decision of 17 December 2026) | Joint measurability of the resulting process. |
| `IsContinuousItoProcess.adapted` | ruled (docs/STOCHASTIC_PLAN.md, section 0, ST4, owner decision of 17 December 2026) | Adaptedness of the resulting process. |
| `IsContinuousItoProcess.ae_continuous` | ruled (docs/STOCHASTIC_PLAN.md, section 0, ST4, owner decision of 17 December 2026) | Almost surely continuous paths. |
| `IsItoProcess.mem_itoClassW`, every finite T | source | Local pathwise square integrability of diffusion, (4.1.4) and Definition 3.3.2. |
| `IsItoProcess.measurable_drift` | ruled (docs/STOCHASTIC_PLAN.md, section 0, ST3, owner decision of 17 December 2026) | Jointly measurable drift. |
| `IsItoProcess.adapted_drift` | source | Adapted drift in Definition 4.1.1. |
| `IsItoProcess.ae_lintegral_drift_lt_top`, one event for all t | source | Local absolute integrability of drift, (4.1.5). |
| `IsItoProcess.ae_eq`, every fixed t | source | Integrated equation, with the interval-wise representative of the stochastic integral. |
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

## Definitions, representatives and junk values

The definitions were read in
`lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotion.lean:34`,
`lean/AnalysisBase/Spec/Stochastic/ItoProcess.lean:53`,
`lean/AnalysisBase/Spec/Stochastic/ContinuousItoProcess.lean:40`,
`lean/AnalysisBase/Spec/Stochastic/ItoIntegralW.lean:52` and
`lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:64`.

- **Bodies: PASS.** The Brownian bundle specifies actual Gaussian laws,
  adaptedness and independence, not just moments. `timeVolume S T` is the
  pullback of real Lebesgue measure restricted to [S,T]; it has no endpoint
  atoms. `itoClassW` uses a lower integral of squares. The Ito bundle requires
  measurable drift and a finite lower integral of its absolute value, in
  addition to the actual integral equation. It does not merely name the SDE.
- **Carriers/types: PASS.** Time is nonnegative real, states and integrands
  are real, and the integral has real-valued representatives. Gaussian laws
  force P to be a probability measure; a zero measure cannot satisfy them.
- **Representative independence: PASS in the a.e. sense used here.**
  Elementary integrals are L² classes; their coefficients are bounded and
  Brownian increments have finite second moments, so `MemLp.toLp` is used on
  its genuine domain. Limits in probability are unique a.e. The integral
  equations use a.e. equality at each fixed time, never equality of arbitrary
  selected representatives at every sample point.
- **Characterization: PASS on the stated domain.** `itoIntegralW` selects
  the probability limit of elementary stochastic integrals whose squared
  time-error converges in probability, exactly (3.3.1). For a jointly
  measurable adapted locally square-integrable process, truncate amplitudes
  and localize the accumulated square integral, approximate by past-time
  step averages, and use the Ito isometry on each localization. This gives
  existence and uniqueness of that limit. It is not a predicate assuming
  the desired headline formula. `IsContinuousItoProcess` additionally
  specifies the regular version needed in the source.
- **Arbitrary choices: PASS for these statements.** The integral body uses
  `Classical.choose` and returns zero if no limit exists. The preceding
  domain argument rules out that branch under the Brownian and W conditions;
  the chosen limit can change on a null set only. No pathwise claim is made
  about this raw choice. Continuous versions are indistinguishable by
  equality on countably many dense times and continuity. Ordinary drift
  integrals are integrable, so their zero fallback is also excluded.

Completeness of the probability space is unnecessary: the arguments use
measurable functions, Gaussian laws, integrability and a.e. statements only.
One can complete the space and filtration, apply the same stochastic-integral
construction, and restrict the resulting a.e. identities back to the original
space; probabilities, elementary integrals and limits in probability agree.
This justifies the general measure-space representation under plan.md section
14 without changing the explicit real/Euclidean state space.

The additional multidimensional definitions were checked in
`lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean:39`,
`lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotionMultidim.lean:42` and
`lean/AnalysisBase/Spec/Stochastic/StochasticDifferentialEquation.lean:70`.
Their bodies, Euclidean carriers, a.e. representative convention,
characterization and absence of arbitrary extra hypotheses all pass in dimension
one. The SDE bundle's finite lower integrals and W membership are essential
safeguards, not an assumed proof of uniqueness.

## Non-vacuity, witnesses and target strength

Wiener space with its Brownian filtration and N₀=Z=1 gives nonempty hypotheses.
For r=alpha=0 the process X=N=1 is a direct solution with finite second moments
on every finite horizon. Nonzero alpha gives the usual lognormal solution.
For clause 2, Gaussian exponential moments and independence imply
E abs(N(t)) = E abs(N₀) exp(rt) < infinity. Thus both ordinary expectations
are genuine; integrability of the product is derived, not silently assumed.

There are no unspecified constants in the conclusions. Clause 3's null event
may depend on B, X, Z, r, alpha and T, but not on t. Clause 1 asserts the
full continuous Ito bundle with both coefficients, clause 2 the mean, and
clause 3 equality of every solution in its stated class, not merely a helper
identity. Equality on dense times and continuous paths yields the uniform-in-time
conclusion. The Stratonovich equation is explicitly outside this note's scope.
The compact-support, L-infinity duality and L-one weak-compactness traps do not
occur; all vector spaces here are finite-dimensional real spaces.

Verdict: PASS
The source, prose and explicit challenge agree with the disclosed, justified
initial-data and solution-class choices. No counterexample applies to their
actual hypotheses; the potential anticipative-initial-value error is excluded
by the time-zero measurable binders.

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
