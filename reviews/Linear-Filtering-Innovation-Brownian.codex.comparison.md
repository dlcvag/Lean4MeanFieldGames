# Linear-Filtering-Innovation-Brownian

## Premises from the source

Øksendal, *Stochastic Differential Equations*, sixth corrected printing, `literature/books/foundations/Oksendal2003.pdf` (MR2001996). I use the book’s complete probability spaces (pp. 8–9), continuous Brownian version (p. 15) and continuous versions of Itô integrals (p. 33).

Sections 6.1–6.2, pp. 85–88, and Theorem 5.2.1 (p. 70) give continuous adapted solutions on t≥0 with dX=FX dt+C dU and dZ=GX dt+D dV, Z₀=0. The independent standard Brownian noises start at zero and the Gaussian initial state is independent of the pair. Deterministic measurable coefficients are bounded on each bounded interval. All variables are scalar and |D| has a positive lower bound on each such interval. At each t the least mean square estimate is E[X_t | σ(Z_s, 0≤s≤t)] (Theorem 6.1.2). In §6.2 the space L(Y,t) is the closed real L² span of 1 and all Y_s through t. The estimate equals the projection onto L(Z,t). Equation (6.2.12), p. 94, defines N_t=Z_t−∫₀ᵗG(s)X̂_s ds. Equation (6.2.14), p. 96, gives R₀=0, dR=D⁻¹dN.

Lemma 6.2.6 and the following paragraph, pp. 96–97, assert real Brownian motion with continuous paths and L(N,t)=L(R,t) for every t. Page 98 expands R as V plus the integrated scaled estimation error.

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
| Xhat, estimate version | source |
| hXhat, IsFilteringEstimate | standing |
| IsFilteringEstimate.measurable, joint version | standing |
| IsFilteringEstimate.ae_eq_starProjection, each T and a.e. s ≤ T | ruled (docs/SPEC_CHANGES.md, 18 Dec, LinearFilteringInnovation) |
| Y in the projection field, L² class representing X_s | typing |
| Y = X_s a.s. in that field | source |
| projection of Y = Xhat_s a.s. in that field | source |
| R, normalized innovation | source |
| hR, expanded equation a.s. at each time | source |
| t, time in the first identity and span equality | source |
| existence target, R satisfies the normalized equation at every fixed time a.s. | source |
| hRc, a.s. continuous paths only in the Brownian assertion | standing |
| existence target, jointly measurable R | standing |
| existence target, all paths continuous | standing |
| IsBrownianReal.toIsPreBrownianReal | standing |
| IsBrownianReal.hasLaw at every finite set | standing |
| IsBrownianReal.cont a.s. | standing |

## Comparison

Verdict: PASS

**Source against note.** Equations (6.2.13) and (6.2.14), the expansion on p. 98, Lemma 6.2.6 and the equality on p. 97 all appear. `lean/AnalysisBase/Stochastic/LinearFilteringInnovationBrownian.lean:268,281,305,318` first subtracts the estimated drift, then constructs one R for all times. It asks for Brownian motion of any a.s. continuous version satisfying the expanded identity. The span equality uses only fixed-time classes, so it legitimately drops continuity. No independence of R from the entire original filtration is claimed.

**Normalization and dependence.** The inverse is bounded on every compact interval by the reciprocal lower bound for |D|. Thus D⁻¹D=1 even when D is negative. The noise integral is a version of V_t. The drift is locally integrable a.s., and adding its time integral to a continuous measurable version of V, replacing the exceptional paths, produces the required R with R₀=0 a.s. It depends on the model and chosen estimate, uniquely up to indistinguishability for continuous versions.

**Strength.** Integrating deterministic step functions against N has squared L² norm ∫f²D² by centered orthogonal increments. Step approximation of D⁻¹ gives a centered Gaussian limit with covariance min(s,t), since the operation preserves joint Gaussianity. Continuous paths then give Brownian motion, excluding a spike modification. Approximation with D recovers N from R in L², proving both span inclusions with constants retained. At time zero both spans contain just constants. All integrals are within their domains.

**Versions and integrals.** The fields in `lean/AnalysisBase/Spec/Stochastic/LinearFilteringInnovation.lean` impose joint measurability and the projection identity for almost every time on each finite interval. Projection contraction gives ∫₀ᵀE|X̂_s|² ds ≤ ∫₀ᵀE|X_s|² ds. Consequently the drift defining N is locally integrable on a common full-measure set. Fubini over integer horizons makes N independent of the version there. The closed spans contain the constant and all indicated slices, each square integrable. In the example below one can take X̂_t=Z_t/(1+t) by Gaussian regression, since the residual is orthogonal to every prior observation.

**Standing model.** The fields below the main hypothesis come from `lean/AnalysisBase/Spec/Stochastic/LinearFiltering.lean:60`. I expanded `IsLinearFilteringProblem` through the two continuous Itô processes and the joint filtered Brownian law. The continuity fields ST7 exclude a driver with a random-time spike, even if every fixed-time law is unchanged. For ordered times each successive vector increment is independent of the past including X₀. Iterating conditional expectation gives independence of X₀ from the whole noise pair on cylinder events and hence on the generated σ-algebra. Conversely one may adjoin independent X₀ to the natural filtration. The linear solution is fixed by X₀ and the noises by the integrating factor formula, so extra compatible information does not change the result. Completion preserves the laws and L² classes. Appendix A, p. 316, permits singular Gaussian laws.

On each finite interval the integrating factor and its inverse are bounded. The isometry gives bounded second moments of X, and Cauchy–Schwarz and the observation equation give the same for Z. The deterministic noise integrands are in the elementary L² closure by step approximation, so the chosen W-integrals agree a.s. with the L² integrals. This rules out the fallback values. A concrete instance takes independent Wiener coordinates U,V, an independent standard normal ξ, F=C=0, G=D=1, X_t=ξ and Z_t=tξ+V_t.

## Mechanical and scope checks

I compared all 4 target signatures in `Challenges/AnalysisBase/Stochastic/LinearFilteringInnovationBrownian.lean` with the declarations under `lean/AnalysisBase/Stochastic/`. They agree after whitespace normalization. `mfg.py coherence` reports the proof with task `OKSENDAL-LINEAR-FILTERING-INNOVATION-BROWNIAN` still open. That is a task record issue and adds no premise. The ledger is stale across the checkout. No argument-free proposition warning concerns this statement. The support, L∞ duality and weak L¹ compactness traps of section 7 do not enter. All stochastic coordinates used in the calculations are real or finite dimensional.
