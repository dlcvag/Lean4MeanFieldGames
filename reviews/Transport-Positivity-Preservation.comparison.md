# Fidelity comparison: Transport-Positivity-Preservation

Auditor: codex (OpenAI). Date: 2026-11-29.

## Source premises and quantifiers

GPV, chapter 4 opening, printed p. 35, and Proposition 4.3, p. 36, checked in literature/books/GomesPimentelVoskanyan2016.pdf. For T>0, smooth periodic b, a classical solution m on T^d×[0,T] to m_t+div(bm)=0 or m_t+div(bm)=Δm, and m(·,0)=m₀≥0, conclude m(x,t)≥0 for every x and t in [0,T]. Chapter conventions include smooth initial data of mass one, but normalization is unused by positivity. The opening chapter convention calling solutions “positive” must not be imported as a premise of this theorem: positivity is its conclusion. This is nonnegativity, not strict positivity.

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
| hm₀_nonneg | source | Initial nonnegativity is the only positivity premise. |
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
| x in hm₀_nonneg | source | Initial inequality at all points. |
| x in conclusion | source | Pointwise spatial conclusion. |
| t in conclusion | source | Arbitrary time. |
| t∈[0,T] in conclusion | source | Includes both endpoints. |

## Comparison and adversarial checks

Source against note: the transport case is explicitly identified in title, Statement and Fidelity; it does not claim the diffusive case. Smoothness is relaxed to C¹, and probability normalization is omitted explicitly. These changes do not obstruct the source argument. The periodic Euclidean model is the concrete torus setting permitted by plan.md section 14. The note matches the implementation and independent challenge: ClassicalBasics.lean, implementation :647 and challenge :80.

Definitions: IsPeriodic unfolds to equality under every integer lattice translation. partialDeriv i f x is fderiv ℝ f x applied to the ith unit vector. None is a bundle with extra fields. The spatial slices and fluxes are genuinely C¹ by hm,hb. Because T>0, [0,T] has unique within-derivatives even at its endpoints, so the time derivative cannot default to zero.

Independent proof for the relaxed regularity: div b is continuous on the compact cell times [0,T]. Choose λ larger than its absolute bound. If w=e^(−λt)m had a negative minimum, periodicity realizes it on the compact cell, at time t>0. The spatial gradient there is zero; the left time derivative is ≤0 even at T. The PDE yields 0≤(λ+div b)m<0, a contradiction. No mass normalization, strict initial positivity, or adjoint solvability is needed. All constants used here may depend on b,T,d; none occurs in the conclusion.

Vacuity/readability: m=m₀=1 and b=0 satisfy everything; zero initial data are also admitted and give a nonnegative, not strictly positive, solution. No integral or division occurs. For d=0 the equation is m_t=0. hb_per, although unused by this proof, is a genuine source torus assumption, not an added analytic restriction. The result is the full named transport positivity assertion.

Citation correction: the checked local GPV source prints Proposition 4.3 on p. 36 but does not label its conclusion (4.6); the note's extra equation number is inaccurate. Proposition and page still identify the correct statement unambiguously.

Verdict: PASS — the stated transport case and its explicitly described regularity/normalization changes are mathematically faithful.

Mechanical check: `python3 tools/mfg.py coherence` completed with 989 notes and 0 problems. Its five task-status warnings concerned other notes; the aggregate notice of 388 undocumented upstream declarations was not a statement-specific warning. No nullary-Prop warning was printed for this statement. This is a fidelity audit, not a fresh compilation or kernel replay.

Known traps: no assertion here identifies the dual of L∞ with L¹, extracts weak subsequences from mere L¹ boundedness, or mistakes support on a restricted measure for compact support inside an open domain. Target-space and derivative/integral issues are addressed above.
