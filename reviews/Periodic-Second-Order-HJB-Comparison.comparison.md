# Fidelity comparison: Periodic-Second-Order-HJB-Comparison

Auditor: codex. Date: 2026-11-29.

## Source premises (recorded before opening target Lean)

Source read before the target Lean: literature/books/GomesPimentelVoskanyan2016.pdf, printed p. 19, Proposition 3.1 and the paragraph immediately following it. Fix T>0, dimension d and viscosity epsilon>=0. Universally quantify classical periodic supersolution u and subsolution v on the closed time cylinder, for the same autonomous H(x,p). The differential inequalities hold on [0,T); terminal data satisfy v(T)<=u(T). Conclusion: v<=u throughout the cylinder. Smooth enough here means actual time and spatial derivatives, not a totalized derivative. There is no convexity premise used in the comparison argument. No constants or witnesses occur. The source already writes epsilon, not just viscosity one.

Verdict: PASS

The source comparison principle, with the explicitly stated time-dependent/residual extension, is mathematically faithful and the note matches the Lean signature.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| d : ℕ | standing | Finite spatial dimension; d=0 is the harmless zero-dimensional case. |
| T : ℝ | source | Terminal time. |
| ν : ℝ | source | Viscosity epsilon in GPV (3.3)-(3.4). |
| hT : 0<T | standing | Nonempty evolution interval. |
| hν : 0≤ν | source | Nonnegative viscosity, including first order. |
| H(t,x,p) | ruled | plan.md section 14, concrete periodic calculus; time-dependent generalization proved below. |
| u₁ | source | Classical subsolution. |
| u₂ | source | Classical supersolution. |
| hu₁_per | standing | Torus lift convention. |
| hu₂_per | standing | Torus lift convention. |
| hu₁_reg | standing | C2 classical functions, represented by global smooth extensions. |
| hu₂_reg | standing | C2 classical functions, represented by global smooth extensions. |
| hsub | ruled | plan.md section 14; comparing residuals instead of each residual with zero, by the same maximum argument below. |
| hT_le | source | Pointwise terminal ordering. |
| t and t∈[0,T] in conclusion | source | Every time including both endpoints. |
| x in conclusion | source | Every spatial point. |
| t, interval membership, x inside hsub | source | Pointwise inequality on [0,T). |
| t and interval membership inside periodicity | standing | Every time slice on [0,T]. |
| x inside terminal ordering | source | All terminal spatial values. |
| IsPeriodic: lattice k and point x | standing | All integer translates and all points, not only almost everywhere. |

## Source → note → Lean

Read `lean/MFG/Uniqueness/TimeDependentComparison.lean:255`, `MFG/Spec/Uniqueness/Basic.lean`, and `AnalysisBase/Spec/Domains/Torus.lean`. The note and actual signature agree: residual comparison on `Ico 0 T`, terminal ordering, and pointwise ordering on `Icc 0 T`. There is no hidden convexity, growth, differentiability of H, or periodicity assumption on H. The source's zero-residual sub/supersolution statement is recovered immediately. This is a comparison theorem, not a uniqueness/existence theorem substituted for comparison.

The note inaccurately says the source fixed viscosity one: the checked page already has epsilon. This does not alter the theorem. Its challenge-omission explanation is stale: gradient and Laplacian are now in `Spec/Uniqueness/Basic.lean` (the move is recorded in `docs/SPEC_CHANGES.md`). No challenge was requested for this declaration.

## Independent proof of the generalized statement

Suppose u₁-u₂ is positive somewhere. Subtract δ(T-t), δ>0 small, and take a positive global maximum on the compact periodic cylinder. It cannot be at T. At its spatial maximum the gradients coincide and the Laplacian of u₁-u₂ is nonpositive. The right time derivative of the modified difference is nonpositive, also at t=0; hence ∂t(u₁-u₂)≤-δ. The residual difference is therefore at least δ because ν≥0, while H cancels at the same (t,x,p), contradicting hsub. This proves the stated extension to arbitrary time-dependent H and ordered residuals without any regularity requirement on H. Global C2 lifts impose no outside-cylinder PDE: a C2 function smooth up to the compact cylinder boundary can be extended in time; periodicity provides the spatial lift.

## Vacuity, definitions, and dependencies

Take T=1, ν=0, H=0, u₁=u₂=0 for a nonempty instance. C2 gives actual coordinate and second derivatives, since `partialDeriv` is fderiv applied to a basis vector; `spatialGrad` collects those derivatives and `spatialLaplacian` sums second coordinate derivatives. All match the Euclidean meanings. No integral or division occurs in the statement. Dimension zero reduces to scalar time comparison and is valid. There are no existential constants/witnesses, so no dependence can be hidden. The standard-language assumptions are readable; the support, L∞ duality, vector-target, and L1 compactness traps are inapplicable. The source's δ/t proof issue is avoided by the linear barrier; the comparison records it without changing the source or misprint registry, as requested.

## Mechanical warnings and scope

Ran `python3 tools/mfg.py coherence` without `--write`: 989 notes, 0 problems. It emitted five unrelated proved/open-task warnings and an aggregate 388-upstream-declarations notice; no warning names this statement or a nullary Prop in its closure. The project definitions used here were also read directly. No other comparison or seeded fixture was consulted. This is a fidelity review, not a fresh kernel/build certification; no build or audit-recording command was run.
