# Kalman-Bucy-Filter

## Premises from the source

Øksendal, *Stochastic Differential Equations*, sixth corrected printing, `literature/books/foundations/Oksendal2003.pdf` (MR2001996). I use the book’s complete probability spaces (pp. 8–9), continuous Brownian version (p. 15) and continuous versions of Itô integrals (p. 33).

Sections 6.1–6.2, pp. 85–88, and Theorem 5.2.1 (p. 70) give continuous adapted solutions on t≥0 with dX=FX dt+C dU and dZ=GX dt+D dV, Z₀=0. The independent standard Brownian noises start at zero and the Gaussian initial state is independent of the pair. Deterministic measurable coefficients are bounded on each bounded interval. All variables are scalar and |D| has a positive lower bound on each such interval. At each t the least mean square estimate is E[X_t | σ(Z_s, 0≤s≤t)] (Theorem 6.1.2).

Theorem 6.2.8, p. 101, requires X̂₀=EX₀, dX̂=FX̂ dt+SG/D²(dZ−GX̂ dt) and S=E(X−X̂)² starting at Var X₀ with S′=2FS+C²−G²S²/D². With only measurable coefficients read the differential equation in integral form, hence a.e.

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
| hZm, strong measurability of each Z_t for Filtration.natural | typing |
| Xhat, estimate process | source |
| hXhatm, joint version for integration | standing |
| hXhat, conditional expectation a.s. for every t | source |
| S, deterministic error variance function | source |
| hS, expected error square at every t | source |
| t, arbitrary nonnegative time | source |
| hF, continuous F only for pointwise differentiation | ruled (plan.md section 7, restricted derivative corollary) |
| hC, continuous C only for pointwise differentiation | ruled (plan.md section 7, restricted derivative corollary) |
| hG, continuous G only for pointwise differentiation | ruled (plan.md section 7, restricted derivative corollary) |
| hD, continuous D only for pointwise differentiation | ruled (plan.md section 7, restricted derivative corollary) |
| existence target, one jointly measurable Xhat | standing |
| existence target, every sample path continuous | standing |
| existence target, conditional expectation a.s. at every fixed t | source |

## Comparison

Verdict: PASS

**Source against note.** Theorem 6.2.8 and both equations are on p. 101. Page 102 continues the example. The scalar gain is K=GS/D², including the sign of G. In `lean/AnalysisBase/Stochastic/KalmanBucyFilter.lean:242,275,320,336` the two drift terms (F−KG)X̂ and KGX and the integrand KD against V reproduce (6.2.28). The Riccati integrand is 2FS−G²S²/D²+C², including the squared error variance. Evaluating at zero gives the stated initial mean and centered variance.

**Division and moments.** The local lower bound for |D| makes every denominator nonzero. Joint measurability and L² contraction give measurable locally bounded S. Then KD is a deterministic locally L² integrand, and both drift terms are integrable along almost every path by Fubini and the moment bounds. Thus none of the filter or Riccati integrals uses a fallback.

**Quantifiers and dependence.** Strong measurability follows from the observation fields in this separable target. The natural filtration uses exactly the slices through t and is subordinate to the ambient σ-algebra, so conditional expectation is genuine. The first target produces one jointly measurable version for the whole model. Continuous versions of the stochastic integral and integrated drift give continuous paths after replacing exceptional paths. The equations then quantify over *any* jointly measurable version agreeing a.s. at each fixed time. Fubini preserves their time integrals. S is determined by the error law, and no solution of a Riccati equation is assumed. The estimate at zero is EX₀ since Z₀ is constant.

**Derivative endpoint.** The integral equation holds without the four continuity assumptions. For example take scalar F=G=0, D=1 and C the indicator of [1,∞). Then S(t)=Var X₀+max(t−1,0) has a corner at 1. Thus the printed differential notation cannot require classical differentiation everywhere. The additional corollary explicitly restricts the coefficients. Continuity of S follows from the integral equation and then the fundamental theorem of calculus gives the stated derivative within [0,∞), including the right derivative at zero. No endpoint or part of the integral claim was dropped.

**Standing model.** The fields below the main hypothesis come from `lean/AnalysisBase/Spec/Stochastic/LinearFiltering.lean:60`. I expanded `IsLinearFilteringProblem` through the two continuous Itô processes and the joint filtered Brownian law. The continuity fields ST7 exclude a driver with a random-time spike, even if every fixed-time law is unchanged. For ordered times each successive vector increment is independent of the past including X₀. Iterating conditional expectation gives independence of X₀ from the whole noise pair on cylinder events and hence on the generated σ-algebra. Conversely one may adjoin independent X₀ to the natural filtration. The linear solution is fixed by X₀ and the noises by the integrating factor formula, so extra compatible information does not change the result. Completion preserves the laws and L² classes. Appendix A, p. 316, permits singular Gaussian laws.

On each finite interval the integrating factor and its inverse are bounded. The isometry gives bounded second moments of X, and Cauchy–Schwarz and the observation equation give the same for Z. The deterministic noise integrands are in the elementary L² closure by step approximation, so the chosen W-integrals agree a.s. with the L² integrals. This rules out the fallback values. A concrete instance takes independent Wiener coordinates U,V, an independent standard normal ξ, F=C=0, G=D=1, X_t=ξ and Z_t=tξ+V_t.

## Mechanical and scope checks

I compared all 4 target signatures in `Challenges/AnalysisBase/Stochastic/KalmanBucyFilter.lean` with the declarations under `lean/AnalysisBase/Stochastic/`. They agree after whitespace normalization. `mfg.py coherence` reports the proof with task `OKSENDAL-KALMAN-BUCY-FILTER` still open. That is a task record issue and adds no premise. The ledger is stale across the checkout. No argument-free proposition warning concerns this statement. The support, L∞ duality and weak L¹ compactness traps of section 7 do not enter. All stochastic coordinates used in the calculations are real or finite dimensional.
