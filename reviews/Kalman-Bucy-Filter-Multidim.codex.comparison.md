# Kalman-Bucy-Filter-Multidim

## Premises from the source

Øksendal, *Stochastic Differential Equations*, sixth corrected printing, `literature/books/foundations/Oksendal2003.pdf` (MR2001996). I use the book’s complete probability spaces (pp. 8–9), continuous Brownian version (p. 15) and continuous versions of Itô integrals (p. 33).

Sections 6.1–6.2, pp. 85–88, and Theorem 5.2.1 (p. 70) give continuous adapted solutions on t≥0 with dX=FX dt+C dU and dZ=GX dt+D dV, Z₀=0. The independent standard Brownian noises start at zero and the Gaussian initial state is independent of the pair. Deterministic measurable coefficients are bounded on each bounded interval. In §6.3, p. 107, X,Z,U,V have respective dimensions n,m,p,r. F,C,G,D have sizes n×n,n×p,m×n,m×r. DDᵀ is invertible at every time with locally bounded inverse. At each t the least mean square estimate is E[X_t | σ(Z_s, 0≤s≤t)] (Theorem 6.1.2).

Theorem 6.3.1, p. 107, requires X̂₀=EX₀, dX̂=FX̂ dt+K(dZ−GX̂ dt), K=SGᵀ(DDᵀ)⁻¹. S=E[(X−X̂)(X−X̂)ᵀ] starts at Cov X₀ with S′=FS+SFᵀ−KGS+CCᵀ in the integral sense.

## Binders and fields

Identical binders shared by several declarations are listed once. Constructor rows also cover the corresponding structure fields.

| Binder or hypothesis | Classification |
|---|---|
| Ω, sample space | standing |
| mΩ, ambient σ-algebra | standing |
| P, underlying measure | standing |
| IsProbabilityMeasure P | standing |
| n, state dimension | source |
| m, observation dimension | source |
| p, system noise dimension | source |
| r, observation noise dimension | source |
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
| system.mem_itoClassW on each interval, per noise entry | standing |
| system.mem_itoClassW joint measurability | standing |
| system.mem_itoClassW adaptedness | standing |
| system.mem_itoClassW a.s. path square integral finite | standing |
| system.measurable_drift per component | ruled (owner decision ST3, docs/STOCHASTIC_PLAN.md) |
| system.adapted_drift | standing |
| system.ae_lintegral_drift_lt_top simultaneously on all finite horizons | standing |
| system.ae_eq integrated equation for each time and component | standing |
| measurable_state | ruled (owner decision ST4, docs/STOCHASTIC_PLAN.md) |
| adapted_state | ruled (owner decision ST4, docs/STOCHASTIC_PLAN.md) |
| ae_continuous_state | ruled (owner decision ST4, docs/STOCHASTIC_PLAN.md) |
| observation, equation for Z | source |
| observation.mem_itoClassW on each interval, per noise entry | standing |
| observation.mem_itoClassW joint measurability | standing |
| observation.mem_itoClassW adaptedness | standing |
| observation.mem_itoClassW a.s. path square integral finite | standing |
| observation.measurable_drift per component | ruled (owner decision ST3, docs/STOCHASTIC_PLAN.md) |
| observation.adapted_drift | standing |
| observation.ae_lintegral_drift_lt_top simultaneously on all finite horizons | standing |
| observation.ae_eq integrated equation for each time and component | standing |
| measurable_observation | ruled (owner decision ST4, docs/STOCHASTIC_PLAN.md) |
| adapted_observation | ruled (owner decision ST4, docs/STOCHASTIC_PLAN.md) |
| ae_continuous_observation | ruled (owner decision ST4, docs/STOCHASTIC_PLAN.md) |
| observation_zero at each sample | source |
| hasGaussianLaw_initial, possibly singular | source |
| measurable_F | standing |
| measurable_C | standing |
| measurable_G | standing |
| measurable_D | standing |
| bounded, one M per horizon for all four coefficient arrays | source |
| isUnit_mul_transpose, DDᵀ invertible at every time | source |
| bounded_inv, one entry bound per horizon | source |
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
| S, deterministic error covariance function | source |
| hS, expected error product at every t,i,j | source |
| t, arbitrary nonnegative time | source |
| i, output or covariance row | source |
| j, covariance column | source |
| hF, continuous F only for pointwise differentiation | ruled (plan.md section 7, restricted derivative corollary) |
| hC, continuous C only for pointwise differentiation | ruled (plan.md section 7, restricted derivative corollary) |
| hG, continuous G only for pointwise differentiation | ruled (plan.md section 7, restricted derivative corollary) |
| hD, continuous D only for pointwise differentiation | ruled (plan.md section 7, restricted derivative corollary) |
| existence target, one jointly measurable Xhat | standing |
| existence target, every sample path continuous | standing |
| existence target, conditional expectation a.s. at every fixed t | source |

## Comparison

Verdict: PASS

**Source against note.** On p. 107 the gain K=SGᵀ(DDᵀ)⁻¹ is n×m. The note imports the initial law and local bounds from §6.2 and retains the full rectangular condition immediately after (6.3.4). In `lean/AnalysisBase/Stochastic/KalmanBucyFilterMultidim.lean:65,103,130,156` the integrated filter has (F−KG)X̂, KGX and a sum over all r coordinates of KD against V. The sum is the noise part of K dZ. The covariance equation is FS+SFᵀ−KGS+CCᵀ, including the final S in the negative term. Its initial matrix is the expectation of the centered outer product. The equations hold row by row or entry by entry. Finite intersections combine the coordinate null sets at any given time.

**Inverse and moments.** Invertibility of DDᵀ is pointwise and local boundedness of its inverse is separate. The inverse never uses a singular fallback. The covariance entries are measurable by joint measurability and locally bounded by Cauchy–Schwarz and L² contraction of conditional expectation. Consequently KD is locally square integrable and the drift terms are locally integrable a.s. The stochastic sum uses a genuine L² integral for each column.

**Quantifiers and dependence.** Strong measurability follows from the observation fields in this separable target. The natural filtration uses exactly the slices through t and is subordinate to the ambient σ-algebra, so conditional expectation is genuine. The first target produces one jointly measurable version for the whole model. Continuous versions of the stochastic integral and integrated drift give continuous paths after replacing exceptional paths. The equations then quantify over *any* jointly measurable version agreeing a.s. at each fixed time. Fubini preserves their time integrals. S is determined by the error law, and no solution of a Riccati equation is assumed. The estimate at zero is EX₀ since Z₀ is constant.

**Derivative endpoint.** The integral equation holds without the four continuity assumptions. For example take scalar F=G=0, D=1 and C the indicator of [1,∞) with all dimensions one. Then S(t)=Var X₀+max(t−1,0) has a corner at 1. Thus the printed differential notation cannot require classical differentiation everywhere. The additional corollary explicitly restricts the coefficients. Continuity of S follows from the integral equation and then the fundamental theorem of calculus gives the stated derivative within [0,∞), including the right derivative at zero. No endpoint or part of the integral claim was dropped.

**Standing model.** The fields below the main hypothesis come from `lean/AnalysisBase/Spec/Stochastic/LinearFilteringMultidim.lean:68`. In `IsLinearFilteringProblemMultidim`, Fin.append combines p+r independent Brownian coordinates. The two continuity fields exclude changes at a random time that spoil whole paths. Adaptation puts X₀ in ℱ₀. Conditioning successively on the past factors any cylinder of increments from X₀, giving independence of the full pair of noises. Conversely the filtration of the pair enlarged by independent X₀ suffices. Deterministic Picard iteration followed by uniqueness gives the same solution in any such filtration. Completion preserves the L² identities. The vector Gaussian requirement permits singular covariance (Appendix A, p. 316).

Finite dimension turns the entry bounds into operator norm bounds. Local boundedness gives elementary L² approximation of every deterministic noise entry. The isometry and Grönwall give uniformly bounded state second moments on each compact interval, then Cauchy–Schwarz gives those of Z. Thus the drift integrals are genuine and the W-integrals have unique a.s. values. For example take n=m=p=1, r=2, D=[1,0], F=C=0, G=1 and independent standard normal ξ and Wiener coordinates. Then X_t=ξ and Z_t=tξ+V¹_t satisfy every condition with DDᵀ=1. The impossible case r<m is already excluded by the source rank condition.

## Mechanical and scope checks

I compared all 4 target signatures in `Challenges/AnalysisBase/Stochastic/KalmanBucyFilterMultidim.lean` with the declarations under `lean/AnalysisBase/Stochastic/`. They agree after whitespace normalization. `mfg.py coherence` reports the proof with task `OKSENDAL-KALMAN-BUCY-FILTER-MULTIDIM` still open. That is a task record issue and adds no premise. The ledger is stale across the checkout. No argument-free proposition warning concerns this statement. The support, L∞ duality and weak L¹ compactness traps of section 7 do not enter. All stochastic coordinates used in the calculations are real or finite dimensional.
