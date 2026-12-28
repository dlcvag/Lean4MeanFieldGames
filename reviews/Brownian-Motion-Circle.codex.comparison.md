# Fidelity comparison: Brownian-Motion-Circle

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

Example 5.1.4, p. 69, (5.1.13): with real standard Brownian B,
Y(t) = (cos B(t), sin B(t)) is a two-dimensional Ito process, starts at (1,0),
stays on the unit circle, and satisfies dY = -(1/2)Y dt + K Y dB,
where K = [[0,-1],[1,0]]. The coordinate drift is
(-cos(B)/2,-sin(B)/2), and diffusion (-sin(B),cos(B)).
There is a single scalar noise, not two independent coordinate noises.
No free initial angle or radius is asserted. The equation holds almost surely
at every nonnegative time, under the source's continuous-version convention.

## Source against note; note against Lean

The source citation `MR2001996` matches the held sixth-edition PDF and the
bibliography. Printed p. 69 was checked both as text and visually: cosine has
diffusion -sin and drift -cos/2; sine has diffusion cos and drift -sin/2.
The note and
`Challenges/AnalysisBase/Stochastic/BrownianMotionCircle.lean:35` have exactly
these signs and factors. Both coordinates use the same B, filtration and
probability measure. No second independent noise is introduced.

The definition of Y is assumed as two pointwise identities and the differential
equations are concluded. This is the source's construction by Ito's formula,
not a hypothesis that already includes the equation. The source says the
solution; the note explicitly states that it proves a solution and does not
assert uniqueness here. This is an accurately labelled existence result under
plan.md section 7's restricted-statements rule, not a purported uniqueness
proof. Its title and Statement say it solves the equation, and Fidelity spells
out the omitted uniqueness claim. General linear SDE uniqueness would supply
that extra assertion, but it is not credited to this target.

## Binder and bundle-field inventory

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
| `Y₁ : ℝ≥0 → Ω → ℝ` | source | First coordinate of Y. |
| `Y₂ : ℝ≥0 → Ω → ℝ` | source | Second coordinate of Y. |
| `hY₁ : ∀ t ω, Y₁ t ω = cos (B t ω)` | source | The specified first coordinate, not an arbitrary circle-valued process. |
| `hY₂ : ∀ t ω, Y₂ t ω = sin (B t ω)` | source | The specified second coordinate. |
| `t` and `ω` in the defining identities | source | All nonnegative times and sample points for the explicit formula. |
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

## Proof sketch, non-vacuity and strength

On canonical Wiener space take Y₁=cos B and Y₂=sin B. All hypotheses are
satisfied. In fact these processes are bounded in absolute value by 1,
jointly measurable and adapted, and a.e. continuous. Their prescribed drift
and diffusion inherit these properties. Their absolute drift integrals on
[0,T] are at most T/2 and their squared diffusion integrals at most T,
so neither integrability nor the selected stochastic integral is being used
outside its proper domain.

Apply the real Ito formula to cos x and sin x, whose first derivatives are
-sin x and cos x and whose second derivatives are -cos x and -sin x.
This produces both equations, including the negative drift in the sine
coordinate. Differentiability is genuine globally; no `fderiv` zero fallback
is involved. Squaring the explicit coordinates gives Y₁²+Y₂²=1 everywhere,
and B(0)=0 a.s. gives initial value (1,0) a.s. There is no missing unit-circle
or initial-value assumption and no claim covering arbitrary starting angles.

There are no free constants or existential coefficient witnesses. The
exceptional sets in raw `IsItoProcess.ae_eq` may depend on t and the coordinate,
because `itoIntegralW` chooses representatives interval by interval. Taking
continuous versions, both sides are continuous; intersect the events for
rational times and both coordinates, then extend by continuity. This gives
the source's simultaneous-time interpretation without asserting path continuity
of the raw `Classical.choose` representative. The target's continuous-Ito
fields explicitly provide continuity of Y itself.

The target asserts both full coordinate equations and the continuous-Ito
properties, rather than only a geometric identity or one coordinate. The real
two-dimensional setting meets the target-space convention; no abstract Banach
space assumptions, compact-support, L-infinity duality, or L-one subsequence
claims enter. The general probability-space formulation is justified in the
definition discussion above and adds no stronger hypothesis than the source.

Verdict: PASS
The two coordinate equations, shared scalar noise, initial value and circle
interpretation agree with Example 5.1.4. The note expressly limits its claim
to the constructed solution and all integral-domain requirements are satisfied.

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
