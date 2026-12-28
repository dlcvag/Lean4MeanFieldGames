# Fidelity comparison: Periodic-Second-Order-HJB-Unique

Auditor: codex. Date: 2026-11-29.

## Source premises (recorded before opening target Lean)

Source read before the target Lean: literature/books/GomesPimentelVoskanyan2016.pdf, printed p. 19, Proposition 3.1. For every pair of classical periodic solutions for the same H and nonnegative viscosity on a finite terminal-value cylinder, equality of terminal values permits comparison in both directions, hence equality everywhere. This is a direct corollary, not a separately numbered uniqueness theorem. No solution existence is asserted and no constants are produced.

Verdict: PASS

This is the explicitly identified two-way corollary of GPV comparison; its pointwise quantifiers and genuine classical derivatives agree with the note.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| d : ℕ | standing | Finite spatial dimension; d=0 is the harmless zero-dimensional case. |
| T : ℝ | source | Terminal time. |
| ν : ℝ | source | Viscosity epsilon in GPV (3.3)-(3.4). |
| hT : 0<T | standing | Nonempty evolution interval. |
| hν : 0≤ν | source | Nonnegative viscosity, including first order. |
| V(t,x) | ruled | plan.md section 14; common forcing absorbed into H-V or cancelled in the two equations. |
| H(t,x,p) | ruled | plan.md section 14, concrete periodic calculus; time-dependent generalization proved below. |
| u₁ | source | Classical subsolution. |
| u₂ | source | Classical supersolution. |
| hu₁_per | standing | Torus lift convention. |
| hu₂_per | standing | Torus lift convention. |
| hu₁_reg | standing | C2 classical functions, represented by global smooth extensions. |
| hu₂_reg | standing | C2 classical functions, represented by global smooth extensions. |
| t and t∈[0,T] in conclusion | source | Every time including both endpoints. |
| x in conclusion | source | Every spatial point. |
| t and interval membership inside periodicity | standing | Every time slice on [0,T]. |
| IsPeriodic: lattice k and point x | standing | All integer translates and all points, not only almost everywhere. |
| heq₁ | source | First classical equation with common forcing. |
| heq₂ | source | Second classical equation with common forcing. |
| hT_eq | source | Equal terminal data. |
| t, interval membership, x in each equation | source | All times in [0,T), all spatial points. |
| x in hT_eq | source | All terminal spatial points. |

## Source → note → Lean and proof sketch

Read `TimeDependentComparison.lean:375` and the spatial/periodicity definitions. Both equations use the same H, V and ν, are imposed on [0,T), and conclude equality on [0,T]. For the time-dependent extension allowed by plan.md section 14, repeat the maximum argument: at a positive maximum of u₁-u₂-δ(T-t), gradients are equal, H and V cancel, and the residual difference is strictly positive. Apply in both orders and use antisymmetry. This independently proves the extension, rather than assuming comparison as a new premise. No convexity or continuity of H or V is needed.

The result claims uniqueness among the stated solutions and does not claim existence. Its use as a corollary is explicit in Fidelity, rather than attributing a separately numbered uniqueness result to the book. All variables are universally quantified; there are no solution-dependent constants or witnesses.

## Definitions, vacuity and known traps

`spatialGrad`, `spatialLaplacian`, `partialDeriv` are respectively the coordinate gradient, sum of coordinate second derivatives, and fderiv evaluated on a basis vector. Global C2 regularity rules out zero fallback. Periodicity is invariance under every integer translate and allows compact-cell extrema. Global extensions represent classical functions smooth up to the time boundary; the PDE is only required on its stated cylinder. T=1, ν=0, H=V=u₁=u₂=0 witnesses satisfiability. Dimension zero is an ordinary terminal-value time comparison. No integral, division, arbitrary choice or quotient representative enters. The known support/duality/weak compactness traps do not apply. The challenge-omission explanation is stale after the documented move of gradient/Laplacian into Spec, but does not alter the statement.

## Mechanical warnings and scope

Ran `python3 tools/mfg.py coherence` without `--write`: 989 notes, 0 problems. It emitted five unrelated proved/open-task warnings and an aggregate 388-upstream-declarations notice; no warning names this statement or a nullary Prop in its closure. The project definitions used here were also read directly. No other comparison or seeded fixture was consulted. This is a fidelity review, not a fresh kernel/build certification; no build or audit-recording command was run.
