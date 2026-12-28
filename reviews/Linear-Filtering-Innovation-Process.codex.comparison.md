# Linear-Filtering-Innovation-Process

## Premises from the source

Øksendal, *Stochastic Differential Equations*, sixth corrected printing, `literature/books/foundations/Oksendal2003.pdf` (MR2001996). I use the book’s complete probability spaces (pp. 8–9), continuous Brownian version (p. 15) and continuous versions of Itô integrals (p. 33).

Sections 6.1–6.2, pp. 85–88, and Theorem 5.2.1 (p. 70) give continuous adapted solutions on t≥0 with dX=FX dt+C dU and dZ=GX dt+D dV, Z₀=0. The independent standard Brownian noises start at zero and the Gaussian initial state is independent of the pair. Deterministic measurable coefficients are bounded on each bounded interval. All variables are scalar and |D| has a positive lower bound on each such interval. At each t the least mean square estimate is E[X_t | σ(Z_s, 0≤s≤t)] (Theorem 6.1.2). In §6.2 the space L(Y,t) is the closed real L² span of 1 and all Y_s through t. The estimate equals the projection onto L(Z,t). Equation (6.2.12), p. 94, defines N_t=Z_t−∫₀ᵗG(s)X̂_s ds.

The projection is taken separately at each s. The time integral needs a measurable version.

## Binders and fields

Identical binders shared by several declarations are listed once. Constructor rows also cover the corresponding structure fields.

| Binder or hypothesis | Classification |
|---|---|
| Ω, sample space | standing |
| mΩ, ambient σ-algebra | standing |
| P, underlying measure | standing |
| P probability in the note | standing |
| Y, input process for the span | source |
| t, nonnegative horizon | source |
| W, candidate L² generator | source |
| W equal a.s. to one or to a slice through t | source |
| s, slice time ≤ t | source |
| X, state | source |
| Z, observations | source |
| Xhat, estimate version | source |
| IsFilteringEstimate.measurable, joint version | standing |
| IsFilteringEstimate.ae_eq_starProjection, each T and a.e. s ≤ T | ruled (docs/SPEC_CHANGES.md, 18 Dec, LinearFilteringInnovation) |
| Y in the projection field, L² class representing X_s | typing |
| Y = X_s a.s. in that field | source |
| projection of Y = Xhat_s a.s. in that field | source |
| G, scalar coefficient | source |
| ω, sample for path evaluation | source |
| Y_s square integrable for the full span interpretation | ruled (owner decision ST9, docs/STOCHASTIC_PLAN.md) |
| G Xhat locally integrable along almost every path | ruled (owner decision ST9, docs/STOCHASTIC_PLAN.md) |

## Comparison

Verdict: PASS

**Source against note.** Step 1 includes constants even for noncentered observations. The split between the class at one time and a version used in a time integral makes (6.2.12) precise. Scalar multiplication by deterministic G(s) commutes with the projection. The three definitions and the constructor are in `lean/AnalysisBase/Spec/Stochastic/LinearFilteringInnovation.lean`.

| Definition | Body | Carrier | Representatives | Characterization | Choice |
|---|---|---|---|---|---|
| linearClosedSpan | Pass. Closure follows real span. | Pass. Closed submodule of real L²(P). | Pass. Each test is a.s. equality. | Pass. On square-integrable slices these are exactly all the generators on p. 88. | Pass. No default representative is inserted for a missing class. |
| IsFilteringEstimate and .mk | Pass. Joint measurability and projection identity on each interval a.e. in time. | Pass. Proposition on real processes with a witnessing L² class for a.e. time. | Pass. Any two witnesses equal a.s. give the same class and projection. | Pass. Integer horizons exhaust time. This gives a version for integration, with no assertion at a prescribed exceptional time. | Pass. Projection onto a closed Hilbert subspace is unique. |
| innovation | Pass. Subtracts the path integral on [0,t] from Z_t. | Pass. Real function of t and ω. | Pass. Versions give the same integrated drift a.s. by Fubini. | Pass. Exactly (6.2.12) on the stated domain, including t=0. | Pass. Off domain the integral defaults to zero and the result to Z_t, as disclosed. |

**Boundary tests.** On a probability space 1 lies in L². If two non-L² observations differ by a nonconstant L² variable, that difference need not be in the Lean span. The new wording deals with this explicitly. Similarly X̂_s=1/s on a one-point space for s>0, X=X̂ and G=1, violates the path condition even though the projection is exact. ST9 keeps that totalized value outside the mathematical claim. At each time where the identity holds the witness implies X_s∈L². An isolated exceptional X_s need not define a projection under the version predicate alone.

For a genuine problem bounded second moments of X on compact horizons follow by the integrating factor and Itô isometry. Projection is contractive, so ∫₀ᵀE|X̂_s|² ds is finite. Bounded G and Cauchy–Schwarz give the asserted path integrability. Joint measurability of the two versions gives agreement for a.e. time on a common full-measure set by Fubini on integer horizons. For instance X=X̂=0, Z=V, G=0 and D=1 give N=V and nontrivial spans. No target confuses a time-a.e. version with a fixed-time estimator.

## Mechanical and scope checks

This is a definition audit with no challenge. `mfg.py coherence` gave no warning for this note. The ledger is stale across the checkout. No argument-free proposition warning concerns this statement. The support, L∞ duality and weak L¹ compactness traps of section 7 do not enter. All stochastic coordinates used in the calculations are real or finite dimensional.
