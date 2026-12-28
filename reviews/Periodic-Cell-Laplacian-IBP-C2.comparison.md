# Fidelity comparison: Periodic-Cell-Laplacian-IBP-C2

Auditor: codex (OpenAI). Date: 2026-11-29. Independent source-first review; no other comparison consulted.

## Source reconstruction (recorded first)

Source premises reconstructed before opening the Lean or challenge: `literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 1 section 1.1.5, Theorem 1.3, printed p.13, with (1.1)–(1.2), and the periodic convention on p.12. For a fixed horizon T>0 and fixed diffusion, two classical solutions of the same quadratic-Hamiltonian MFG have the same initial density and terminal value. Densities are nonnegative probability densities. The coupling is strictly Lasry–Lions monotone for every distinct admissible pair of densities, as in (1.22). Subtract the two HJB and FP equations, multiply by the opposite differences and integrate over the torus and time. Periodicity cancels boundary flux; the diffusion terms cancel by integration by parts. Strict monotonicity yields equality of densities; HJB comparison (Proposition 3.1, p.19, equations on [0,T)) with the common terminal datum yields equality of values. The proof uses the ordinary identity integral v Delta u = - integral Du dot Dv for periodic u in C2 and v in C1. This identity is an auxiliary calculus lemma, not separately numbered here. The printed uniqueness theorem is quadratic; a general convex time-dependent Hamiltonian, nonnegative rather than positive diffusion, and pair-specific spacetime monotonicity require an independent justification.

## Comparison and verdict

Verdict: PASS

The note states precisely the auxiliary periodic Green identity used in the source uniqueness proof; it does not attribute a separately numbered integration-by-parts theorem to GPV. The actual statement in `lean/MFG/Uniqueness/LasryLionsMonotone.lean:125` agrees with the displayed formula, with the negative sign and order of derivatives intact. There is no challenge for this declaration in the requested audit scope.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : ℕ | standing | Dimension of the unit torus; d=0 gives the trivial empty-sum identity. |
| u | source | Periodic scalar function to which the Laplacian is applied. |
| v | source | Periodic scalar multiplier. |
| hu_per : IsPeriodic u | source | Integer-translation invariance, the periodic boundary convention on source p.12. |
| hv_per : IsPeriodic v | source | Same periodic convention for the multiplier. |
| hu_reg : ContDiff ℝ 2 u | source | Two spatial derivatives for the classical Laplacian and integration by parts. |
| hv_reg : ContDiff ℝ 1 v | source | One derivative for the multiplier. |
| k : Fin d → ℤ (IsPeriodic body) | standing | Every integer lattice period. |
| x (IsPeriodic body) | standing | Every spatial point; not only points in the chosen cell. |
| i : Fin d (partialDeriv/Laplacian body) | typing | Coordinate derivative/sum index. |
| x (partialDeriv/Laplacian body) | typing | Evaluation point of the genuine classical derivative. |
| i : Fin d (euclideanCell body) | typing | Each coordinate belongs to (0,1]. |

Definition closure checked directly: `IsPeriodic f` in `AnalysisBase.Spec.Domains.Torus` requires f(x+k)=f(x) for every lattice vector and point. `partialDeriv i f x` is the Fréchet derivative applied to the ith Euclidean unit vector. `euclideanCell d` requires each coordinate in (0,1]. `spatialLaplacian u x` in `MFG.Spec.Uniqueness.Basic` is the finite sum of iterated coordinate derivatives. There are no project-defined structures used by this statement: the linked Smooth-Periodic-Function note does not insert a `SmoothPeriodic` bundle or an unwanted C-infinity assumption. The actual hypotheses are unbundled periodicity and C2/C1.

Body/carrier checks for these dependent definitions: each is the ordinary Euclidean/periodic object claimed. They involve neither chosen torus representatives nor arbitrary selected witnesses. Under the regularity premises, differentiating u once gives a C1 periodic function, and differentiating v once gives a continuous function. Hence both integrands are continuous on the closed cube and integrable on its half-open unit cell. The Bochner integrals therefore cannot be zero merely because integrability failed. The C2 hypothesis also rules out either application of fderiv becoming a default zero.

Independent proof sketch: apply one-dimensional integration by parts in coordinate i to (partial_i u)v, integrate in the remaining coordinates, and cancel the two opposite-face traces by periodicity of partial_i u and v. Continuity on the compact cube justifies Fubini, the classical integral, and summing the finitely many coordinate identities. Changing from the closed cube to (0,1]^d removes only null boundary faces for positive d. For d=0 the gradient and Laplacian sums are empty and the equality is 0=0 on the one-point cell. This verifies the concrete torus convention of plan.md section 14 without a hidden normalization constant.

No constants or existential witnesses occur in the conclusion. The cell is the fixed unit-period cell, so normalized torus measure and Euclidean cell volume agree. Constants u,v are inhabited witnesses. A nontrivial check is d=1 and u=v=sin(2*pi*x): both sides are -2*pi². This confirms the sign and derivative pairing. This is the full Green identity claimed, not a weaker assertion with an integrability assumption smuggled in as the desired conclusion. It is standard readable calculus; none of the support, scalar-duality, vector-target or L1 weak-subsequence traps occurs.

Mechanical check: `mfg.py coherence` printed no warning for this declaration or nullary Prop; the failure was the stale ledger, with unrelated open-task warnings and an aggregate missing-upstream count. The note's explanation that spatialLaplacian is outside Spec is now stale, since it is in `MFG.Spec.Uniqueness.Basic`; this metadata explanation does not affect the identity. No build or new replay receipt is claimed.
