# Linear-Filtering-Problem-Multidim

## Premises from the source

Øksendal, *Stochastic Differential Equations*, sixth corrected printing, `literature/books/foundations/Oksendal2003.pdf` (MR2001996). I use the book’s complete probability spaces (pp. 8–9), continuous Brownian version (p. 15) and continuous versions of Itô integrals (p. 33).

Sections 6.1–6.2, pp. 85–88, and Theorem 5.2.1 (p. 70) give continuous adapted solutions on t≥0 with dX=FX dt+C dU and dZ=GX dt+D dV, Z₀=0. The independent standard Brownian noises start at zero and the Gaussian initial state is independent of the pair. Deterministic measurable coefficients are bounded on each bounded interval. In §6.3, p. 107, X,Z,U,V have respective dimensions n,m,p,r. F,C,G,D have sizes n×n,n×p,m×n,m×r. DDᵀ is invertible at every time with locally bounded inverse. At each t the least mean square estimate is E[X_t | σ(Z_s, 0≤s≤t)] (Theorem 6.1.2).

The model is (6.2.1)–(6.2.2) with the condition below (6.3.4), allowing rectangular noise.

## Binders and fields

Identical binders shared by several declarations are listed once. Constructor rows also cover the corresponding structure fields.

| Binder or hypothesis | Classification |
|---|---|
| Ω, sample space | standing |
| mΩ, ambient σ-algebra | standing |
| P, underlying measure | standing |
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

## Comparison

Verdict: PASS

**Body — pass.** `lean/AnalysisBase/Spec/Stochastic/LinearFilteringMultidim.lean` and `.mk` encode (6.3.1) and (6.3.2) with row sums FᵢⱼXʲ and GₖⱼXʲ. The two Itô equations separately sum C against U and D against V. The initial observation vanishes for every sample. The note explicitly imports the initial law and local conditions from p. 88. This is the same linear problem introduced there in (6.2.1)–(6.2.2).

**Carrier — pass.** The sizes n×n, n×p, m×n and m×r give the printed products. The extra affine model on p. 108 plays no role. Brownian independence enforces probability normalization. Zero-dimensional coordinate types just give the corresponding empty identities and are unnecessary for nonvacuity.

**Representatives — pass.** Each finite sum and a.s. equation is independent of integral representatives. A finite intersection suffices over components at fixed time, and rational times identify continuous versions. Exact initial zero and adaptation are conditions on the given versions. Null changes can be handled on the completed source space.

**Characterization — pass.** A vector Gaussian law is required, so mere marginal normality cannot substitute. Joint measurability, adaptation and a.s. continuity of the two processes sit outside the componentwise Itô predicates. Each product drift inherits measurability and is locally integrable along continuous paths. The Brownian and initial conditions suffice in both directions as follows.

**Standing model.** In `IsLinearFilteringProblemMultidim`, Fin.append combines p+r independent Brownian coordinates. The two continuity fields exclude changes at a random time that spoil whole paths. Adaptation puts X₀ in ℱ₀. Conditioning successively on the past factors any cylinder of increments from X₀, giving independence of the full pair of noises. Conversely the filtration of the pair enlarged by independent X₀ suffices. Deterministic Picard iteration followed by uniqueness gives the same solution in any such filtration. Completion preserves the L² identities. The vector Gaussian requirement permits singular covariance (Appendix A, p. 316).

Finite dimension turns the entry bounds into operator norm bounds. Local boundedness gives elementary L² approximation of every deterministic noise entry. The isometry and Grönwall give uniformly bounded state second moments on each compact interval, then Cauchy–Schwarz gives those of Z. Thus the drift integrals are genuine and the W-integrals have unique a.s. values. For example take n=m=p=1, r=2, D=[1,0], F=C=0, G=1 and independent standard normal ξ and Wiener coordinates. Then X_t=ξ and Z_t=tξ+V¹_t satisfy every condition with DDᵀ=1. The impossible case r<m is already excluded by the source rank condition.

**Choice — pass.** `isUnit_mul_transpose` precedes the compact bounds on the inverse, so a singular matrix cannot pass via a zero inverse. Neither selection of an inverse of D itself nor a choice of integral representative changes membership.

## Mechanical and scope checks

This is a definition audit with no challenge. `mfg.py coherence` gave no warning for this note. The ledger is stale across the checkout. No argument-free proposition warning concerns this statement. The support, L∞ duality and weak L¹ compactness traps of section 7 do not enter. All stochastic coordinates used in the calculations are real or finite dimensional.
