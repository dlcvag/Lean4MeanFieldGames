# Fidelity comparison: Transport-Mass-Conservation

Auditor: codex (OpenAI). Date: 2026-11-29.

## Source premises and quantifiers

GPV, Regularity Theory for Mean-Field Game Systems (2016), chapter 4 opening and Proposition 4.1, printed p. 35, checked in literature/books/GomesPimentelVoskanyan2016.pdf. Standing setting: T>0, spatial torus T^d, smooth periodic b and classical smooth m, initial condition m(·,0)=m₀; source starts with smooth nonnegative m₀ of mass one. For every time in the lifespan, a solution of either m_t+div(bm)=0 or m_t+div(bm)=Δm has mass one. Its proof differentiates the integral and integrates a divergence over the torus. Neither nonnegativity nor normalization is used to show constancy of mass. The source's phrase “all t≥0” is understood inside the solution's time interval. The transport and diffusive equations are separate cases.

This source reconstruction was written before opening the implementation or challenge. Citation-discovery searches had exposed excerpts of note prose; the mathematical reconstruction above is based on the source passages themselves. No other comparison or seeded fixture was read.

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d | standing | Euclidean torus dimension; d=0 gives the valid singleton/ODE case. |
| T | source | Time horizon. |
| hT | standing | Positive lifespan. |
| m | source | Candidate density, not assumed nonnegative. |
| b | source | Drift. |
| m₀ | source | Initial data. |
| hm | standing | Explicit C¹ portion of source smoothness; relaxation justified below. |
| hm_per | standing | Functions on the torus are periodic lifts. |
| hb | standing | Explicit C¹ portion of source smoothness. |
| hb_per | standing | Periodic drift from torus setting. |
| hpde | source | Transport equation, not its diffusive alternative. |
| hm₀ | source | Pointwise initial equality. |
| t in hm_per | source | Every t in [0,T]. |
| t in hb_per | source | Every t in [0,T]. |
| t∈[0,T] in hm_per | source | Lifespan restriction. |
| t∈[0,T] in hb_per | source | Lifespan restriction. |
| k in IsPeriodic | typing | Every integer lattice vector represents the same torus point. |
| x in IsPeriodic | standing | Equality under every integer translation at every point. |
| x in hpde | source | Every spatial point. |
| t in hpde | source | Every time. |
| t∈[0,T] in hpde | source | Equation holds throughout the stated lifespan. |
| i in divergence sum | typing | Finite coordinate index. |
| x in hm₀ | source | Initial data at all points. |
| t in conclusion | source | Arbitrary time. |
| t∈[0,T] in conclusion | source | Includes both endpoints. |
| x in both integrals | typing | Bound spatial integration variable. |
| i in euclideanCell | typing | Each coordinate belongs to (0,1]. |

## Comparison and adversarial checks

Source against note: the transport case is explicitly identified in title, Statement and Fidelity; it does not claim the diffusive case. Smoothness is relaxed to C¹, and probability normalization is omitted explicitly. These changes do not obstruct the source argument. The periodic Euclidean model is the concrete torus setting permitted by plan.md section 14. The note matches the implementation and independent challenge: ClassicalBasics.lean, implementation :513 and challenge :29.

Definitions: IsPeriodic unfolds to equality under every integer lattice translation. partialDeriv i f x is fderiv ℝ f x applied to the ith unit vector. euclideanCell d is exactly the half-open cell (0,1]^d, with ordinary Euclidean volume. None is a bundle with extra fields. The spatial slices and fluxes are genuinely C¹ by hm,hb. Because T>0, [0,T] has unique within-derivatives even at its endpoints, so the time derivative cannot default to zero.

Independent proof for the general-mass C¹ statement: integrating each coordinate derivative of the periodic C¹ flux cancels opposite faces. Thus ∫m_t=0. The joint C¹ regularity on the compact cell times [0,T] permits the time FTC and Fubini (or differentiation under the integral), giving ∫m(t)=∫m(0). This works for signed m and any finite mass. Both m(t) and m₀=m(0) are continuous on the compact cell closure and hence integrable on the cell: neither side is a junk zero. The case d=0 is the ODE m_t=0 on a singleton with unit volume.

Vacuity/readability: m=m₀=c and b=0 are examples for every real c, including a negative c; no hidden positivity or normalized-mass premise is used. There is no existential witness or constant in the conclusion. The statement conserves mass itself, not merely an unrelated bound.

Verdict: PASS — the stated transport case and its explicitly described regularity/normalization changes are mathematically faithful.

Mechanical check: `python3 tools/mfg.py coherence` completed with 989 notes and 0 problems. Its five task-status warnings concerned other notes; the aggregate notice of 388 undocumented upstream declarations was not a statement-specific warning. No nullary-Prop warning was printed for this statement. This is a fidelity audit, not a fresh compilation or kernel replay.

Known traps: no assertion here identifies the dual of L∞ with L¹, extracts weak subsequences from mere L¹ boundedness, or mistakes support on a restricted measure for compact support inside an open domain. Target-space and derivative/integral issues are addressed above.
