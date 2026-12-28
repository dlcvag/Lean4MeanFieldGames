# Linear-Filtering-Gaussian-Process

## Premises from the source

Øksendal, *Stochastic Differential Equations*, sixth corrected printing, `literature/books/foundations/Oksendal2003.pdf` (MR2001996). I use the book’s complete probability spaces (pp. 8–9), continuous Brownian version (p. 15) and continuous versions of Itô integrals (p. 33).

Sections 6.1–6.2, pp. 85–88, and Theorem 5.2.1 (p. 70) give continuous adapted solutions on t≥0 with dX=FX dt+C dU and dZ=GX dt+D dV, Z₀=0. The independent standard Brownian noises start at zero and the Gaussian initial state is independent of the pair. Deterministic measurable coefficients are bounded on each bounded interval. All variables are scalar and |D| has a positive lower bound on each such interval. At each t the least mean square estimate is E[X_t | σ(Z_s, 0≤s≤t)] (Theorem 6.1.2).

Lemma 6.2.3, p. 92, asserts joint Gaussianity of (X,Z) for every finite collection of times.

## Binders and fields

Identical binders shared by several declarations are listed once. Constructor rows also cover the corresponding structure fields.

| Binder or hypothesis | Classification |
|---|---|
| Ω, sample space | standing |
| mΩ, ambient σ-algebra | standing |
| P, underlying measure | standing |
| IsProbabilityMeasure P | standing |
| X, state process | source |
| Z, observations | source |
| U, state noise | source |
| V, observation noise | source |
| F, state drift coefficient | source |
| C, state noise coefficient | source |
| G, observation drift coefficient | source |
| D, observation noise coefficient | source |
| ℱ, any compatible filtration | ruled (plan.md section 14) |
| h, linear filtering problem expanded below | standing |
| brownian, concatenated U and V | standing |
| brownian.toIsPreBrownianMotion, zero start | standing |
| brownian.isPreBrownianReal_coord, each coordinate | standing |
| brownian.isPreBrownianReal_coord.hasLaw, every finite time set | standing |
| brownian.iIndepFun_coord, independent coordinate processes | standing |
| brownian.adapted, at every time | standing |
| brownian.indep_sub, increment independent of ℱ_s for every s ≤ t | standing |
| ae_continuous_U | ruled (owner decision ST7, docs/STOCHASTIC_PLAN.md) |
| ae_continuous_V | ruled (owner decision ST7, docs/STOCHASTIC_PLAN.md) |
| system, equation for X | source |
| system.toIsItoProcess | standing |
| system.mem_itoClassW on each interval, per noise entry | standing |
| system.mem_itoClassW joint measurability | standing |
| system.mem_itoClassW adaptedness | standing |
| system.mem_itoClassW a.s. path square integral finite | standing |
| system.measurable_drift per component | ruled (owner decision ST3, docs/STOCHASTIC_PLAN.md) |
| system.adapted_drift | standing |
| system.ae_lintegral_drift_lt_top simultaneously on all finite horizons | standing |
| system.ae_eq integrated equation for each time and component | standing |
| system.measurable | ruled (owner decision ST4, docs/STOCHASTIC_PLAN.md) |
| system.adapted | ruled (owner decision ST4, docs/STOCHASTIC_PLAN.md) |
| system.ae_continuous | ruled (owner decision ST4, docs/STOCHASTIC_PLAN.md) |
| observation, equation for Z | source |
| observation.toIsItoProcess | standing |
| observation.mem_itoClassW on each interval, per noise entry | standing |
| observation.mem_itoClassW joint measurability | standing |
| observation.mem_itoClassW adaptedness | standing |
| observation.mem_itoClassW a.s. path square integral finite | standing |
| observation.measurable_drift per component | ruled (owner decision ST3, docs/STOCHASTIC_PLAN.md) |
| observation.adapted_drift | standing |
| observation.ae_lintegral_drift_lt_top simultaneously on all finite horizons | standing |
| observation.ae_eq integrated equation for each time and component | standing |
| observation.measurable | ruled (owner decision ST4, docs/STOCHASTIC_PLAN.md) |
| observation.adapted | ruled (owner decision ST4, docs/STOCHASTIC_PLAN.md) |
| observation.ae_continuous | ruled (owner decision ST4, docs/STOCHASTIC_PLAN.md) |
| observation_zero at each sample | source |
| hasGaussianLaw_initial, possibly singular | source |
| measurable_F | standing |
| measurable_C | standing |
| measurable_G | standing |
| measurable_D | standing |
| bounded, one M per horizon for all four coefficient arrays | source |
| bounded_away_D, one positive δ per horizon | source |
| ElementaryGen.a, left time | ruled (owner decision ST2, docs/STOCHASTIC_PLAN.md) |
| ElementaryGen.b, right time | ruled (owner decision ST2, docs/STOCHASTIC_PLAN.md) |
| ElementaryGen.e, random coefficient | ruled (owner decision ST2, docs/STOCHASTIC_PLAN.md) |
| ElementaryGen.le_a, S ≤ a | ruled (owner decision ST2, docs/STOCHASTIC_PLAN.md) |
| ElementaryGen.a_le_b | ruled (owner decision ST2, docs/STOCHASTIC_PLAN.md) |
| ElementaryGen.b_le, b ≤ T | ruled (owner decision ST2, docs/STOCHASTIC_PLAN.md) |
| ElementaryGen.measurable_e at a | ruled (owner decision ST2, docs/STOCHASTIC_PLAN.md) |
| ElementaryGen.bounded_e, one bound for all samples | ruled (owner decision ST2, docs/STOCHASTIC_PLAN.md) |
| I, arbitrary finite time set in IsGaussianProcess | source |
| hasGaussianLaw for the family of pairs on I | source |

## Comparison

Verdict: PASS

**Source and note.** Lemma 6.2.3 concerns the full joint process. In `lean/AnalysisBase/Stochastic/LinearFilteringGaussian.lean:451` the output is `IsGaussianProcess (fun t ω ↦ (X t ω, Z t ω)) P`. Every finite set of times is tested at once, with both coordinates. Reordering and repeating times are linear maps, so finite sets and the note’s finite lists are equivalent. Real pairs and Euclidean two-vectors have equivalent Gaussian laws under the coordinate isomorphism.

**Strength and dependence.** For any finite family the explicit linear solution expresses X using the initial Gaussian and deterministic integrals against U. The observation drift is an L² limit of linear combinations of that same Gaussian family, and V supplies independent Gaussian integrals. Testing linear combinations proves joint normality, including time zero and singular covariance. There is no assumed joint Gaussianity of the outputs, free covariance witness or dependence on a choice of observation times in the hypotheses.

**Standing model.** The fields below the main hypothesis come from `lean/AnalysisBase/Spec/Stochastic/LinearFiltering.lean:60`. I expanded `IsLinearFilteringProblem` through the two continuous Itô processes and the joint filtered Brownian law. The continuity fields ST7 exclude a driver with a random-time spike, even if every fixed-time law is unchanged. For ordered times each successive vector increment is independent of the past including X₀. Iterating conditional expectation gives independence of X₀ from the whole noise pair on cylinder events and hence on the generated σ-algebra. Conversely one may adjoin independent X₀ to the natural filtration. The linear solution is fixed by X₀ and the noises by the integrating factor formula, so extra compatible information does not change the result. Completion preserves the laws and L² classes. Appendix A, p. 316, permits singular Gaussian laws.

On each finite interval the integrating factor and its inverse are bounded. The isometry gives bounded second moments of X, and Cauchy–Schwarz and the observation equation give the same for Z. The deterministic noise integrands are in the elementary L² closure by step approximation, so the chosen W-integrals agree a.s. with the L² integrals. This rules out the fallback values. A concrete instance takes independent Wiener coordinates U,V, an independent standard normal ξ, F=C=0, G=D=1, X_t=ξ and Z_t=tξ+V_t.

## Mechanical and scope checks

I compared the target signature in `Challenges/AnalysisBase/Stochastic/LinearFilteringGaussian.lean` with the declarations under `lean/AnalysisBase/Stochastic/`. The signatures agree after whitespace normalization. `mfg.py coherence` reports the proof with task `OKSENDAL-LINEAR-FILTERING-GAUSSIAN-PROCESS` still open. That is a task record issue and adds no premise. The ledger is stale across the checkout. No argument-free proposition warning concerns this statement. The support, L∞ duality and weak L¹ compactness traps of section 7 do not enter. All stochastic coordinates used in the calculations are real or finite dimensional.
