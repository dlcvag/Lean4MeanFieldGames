# Ito-Diffusion

## Premises from the source

Øksendal, *Stochastic Differential Equations*, sixth corrected printing, `literature/books/foundations/Oksendal2003.pdf` (MR2001996). I use the book’s complete probability spaces (pp. 8–9), continuous Brownian version (p. 15) and continuous versions of Itô integrals (p. 33).

Definition 7.1.1, pp. 116–117, with Theorem 5.2.1, p. 70, takes deterministic start (s,x), an m-dimensional Brownian motion B and autonomous globally Lipschitz b and σ on ℝⁿ with values in ℝⁿ and n×m matrices. The continuous adapted solution satisfies dX=b(X)dt+σ(X)dB for t≥s, X_s=x. Growth and finite-horizon second moments follow. The chapter then uses s=0, B starting at zero, law Qˣ and expectation Eˣ for each x.

Time translation uses the increments B_{s+h}−B_s in (7.1.6).

## Binders and fields

Identical binders shared by several declarations are listed once. Constructor rows also cover the corresponding structure fields.

| Binder or hypothesis | Classification |
|---|---|
| Ω, sample space | standing |
| mΩ, ambient σ-algebra | standing |
| P, underlying measure | standing |
| n, state dimension | source |
| m, noise dimension | source |
| b, drift | source |
| σ, n by m dispersion | source |
| B, m-dimensional driver | source |
| ℱ, any compatible filtration | ruled (plan.md section 14) |
| X, candidate process | source |
| s, initial time | source |
| x, initial state | source |
| exists_lipschitz, one D for every y and z | source |
| brownian, filtered driver | source |
| brownian.toIsPreBrownianMotion, zero start | standing |
| brownian.isPreBrownianReal_coord, each coordinate | standing |
| brownian.isPreBrownianReal_coord.hasLaw, every finite time set | standing |
| brownian.iIndepFun_coord, independent coordinate processes | standing |
| brownian.adapted, at every time | standing |
| brownian.indep_sub, increment independent of ℱ_s for every s ≤ t | standing |
| measurable_brownian, joint in time and sample | ruled (owner decision ST6, docs/STOCHASTIC_PLAN.md) |
| ae_continuous_brownian | standing |
| measurable, joint for solution | standing |
| adapted, including measurable extension before start | standing |
| ae_continuousOn from start | standing |
| lintegral_sq_lt_top for every horizon | standing |
| ae_eq for each time after or at start and each coordinate | standing |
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

**Body — pass.** `lean/AnalysisBase/Spec/Stochastic/ItoDiffusion.lean:55–83` and `.mk` encode all six numbered conditions. The square root is the Frobenius norm. One D works for both coefficients everywhere. The integrated equation starts at x, including at t=s, with one sum over the noise coordinates. For T<s the time interval is empty. A constant extension before s is adapted and measurable.

**Carrier — pass.** This is a proposition about a specified tuple, with autonomous Euclidean coefficients. One may take arbitrary finite dimensions, including the empty sums. The filtered driver has the law at every finite set of times and independent coordinates. The increment condition also forces independence from the past in an enlarged filtration. Picard iteration from the deterministic start uses only increments after the start. The same iterates work there, and the Lipschitz L² estimate followed by Grönwall identifies any adapted solution. Thus the general filtration does not change the law being used. The coordinate independence field implies probability normalization even for an empty index set (see `IsPreBrownianMotion.isProbabilityMeasure`). Joint measurability of B is the explicit ST6 restriction. On the book’s completed filtration one may replace exceptional paths by zero, obtaining joint measurability by time discretization without changing stochastic integrals.

**Representatives — pass.** The SDE equality is a.s. for each coordinate and fixed time. Countably many rational times and continuous versions give indistinguishability on the solution interval. Joint measurability and adaptation are version conditions. An arbitrary modification need not retain them. Neither a version choice before s nor an L² representative enters the law after s.

**Characterization — pass on the stated restriction.** The source’s Lipschitz bound gives linear growth by comparison with zero, hence measurable coefficients and the moment bound of (5.2.5) on every finite interval. Conversely the fields give exactly the integral solution with that bound and Brownian regularity. Taking zero coefficients and constant X=x with a continuous canonical B works for any s. A nonconstant example is X_t=x+B_t−B_s after s for identity dispersion with equal dimensions.

**Choice — pass.** Continuous paths and linear growth make the drift integrable and the diffusion entries locally pathwise square integrable. They are jointly measurable and adapted, hence in `itoClassW`. In `lean/AnalysisBase/Spec/Stochastic/ItoIntegralW.lean` the chosen probability limit exists by elementary approximation and is unique a.s. by localization and Itô isometry. The zero fallback cannot supply a missing SDE. The stated constructor exposes the solution conditions directly and assumes no existence theorem.

## Mechanical and scope checks

This is a definition audit with no challenge. `mfg.py coherence` gave no warning for this note. The ledger is stale across the checkout. No argument-free proposition warning concerns this statement. The support, L∞ duality and weak L¹ compactness traps of section 7 do not enter. All stochastic coordinates used in the calculations are real or finite dimensional.
