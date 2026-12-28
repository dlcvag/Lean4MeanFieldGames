# Fidelity comparison: Cylinder-First-Order-HJB-Unique

Auditor: codex. Date: 2026-11-24.

## Source premises and quantifiers (first pass)

Source premises recorded before reading the note statement or its formalization.

Evans §10.2, printed pp.586-587: fix T>0, H(p,x), initial datum g; solutions are bounded uniformly continuous viscosity solutions on R^n x [0,T], with equality u=g at t=0. The endpoint lemma on p.586 quantifies over every smooth touching test and contact point, extending the viscosity inequalities to t=T. The uniqueness theorem on p.587 assumes |H(p,x)-H(q,x)|<=C|p-q| and |H(p,x)-H(p,y)|<=C|x-y|(1+|p|), for all p,q,x,y and one C>0, and concludes at most one solution. A first-order periodic CLASSICAL uniqueness result follows independently from maximum comparison; it requires finite positive T, two C1 periodic functions, their PDE equality on the slab, and their common terminal value. This is a restriction/general consequence, not the printed viscosity statement on p.586.

## Comparison and independent argument

Verdict: FAIL

This is a true classical uniqueness statement and matches its Lean and challenge signatures. It fails source fidelity: the only cited source is Evans section 10.2 p.586, which is the endpoint-extremum lemma, while the uniqueness theorem is p.587 for bounded uniformly continuous viscosity solutions under Hamiltonian Lipschitz assumptions. Fidelity does not say what that theorem covers or acknowledge that this note proves only a classical periodic result. Thus it does not meet plan.md section 7's explicit requirement for a restricted statement. Alternatively it can be presented as a project corollary of classical comparison, with the required provenance and tag.

Counterexample to equality of scope, not to this valid Lean theorem: take H=0 and g(x)=|sin(2 pi x)| on R, periodically extended. Then u(t,x)=g(x) is a bounded uniformly continuous viscosity solution of u_t=0 with its prescribed initial (or terminal) datum; at every smooth spacetime contact the test's time derivative is zero. It is not C1 at the integers and has no `C1PeriodicTest` representative agreeing pointwise. Evans' uniqueness applies; this target cannot be instantiated. Merely mentioning C1 in Statement does not supply the missing comparison in Fidelity.

For the mathematical claim itself, apply the positive-maximum proof to u1-u2-delta(T-t), as in the preceding comparison audit, and then interchange u1 and u2. Equal spatial gradients cancel arbitrary time-dependent H. Antisymmetry proves the stated equality; no source Lipschitz assumption is necessary in this classical compact setting. A periodic C1 lift is bounded and uniformly continuous on the finite slab by compactness of a fundamental spatial cell; its periodic maximum is attained there. Thus the periodic specialization is valid even though Evans states the result on Euclidean space. This is the independent proof sketch justifying the concrete-setting generalization of plan.md section 14, but it does not repair the missing source disclosure. Zero functions with H=0 and T=1 witness satisfiability. There are no integral or division fallbacks. All output points are universally quantified and there are no conclusion witnesses or hidden uniform constants. The target is full classical uniqueness in its announced model, not full viscosity uniqueness.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason / ruling |
|---|---|---|
| d : Nat | ruled | Concrete periodic model under plan.md section 14; same proof works in d=0. |
| T : Real | source | Finite time horizon. |
| hT : 0<T | source | Positive time horizon. |
| H | ruled | Concrete time-dependent equation under plan.md section 14; independent maximum argument below. |
| u1 | excess | C1 classical restriction is absent from the cited viscosity theorem; Fidelity does not disclose it as a restriction. |
| u2 | excess | Same undocumented restriction of the cited Evans theorem. |
| u1.toFun | typing | Real function on the Euclidean cylinder; the bundle carrier. |
| u1.contDiff | excess | Global C1 restriction of viscosity solutions. D3 approves the test carrier, not this undisclosed restriction of Evans uniqueness. |
| u1.periodic | ruled | Periodic specialization of the Euclidean source under plan.md section 14 and owner decision D3 (pending_decisions.md; docs/SPEC_CHANGES.md, 3 November 2026). |
| u2.toFun | typing | Real function on the Euclidean cylinder; the bundle carrier. |
| u2.contDiff | excess | Global C1 restriction of viscosity solutions. D3 approves the test carrier, not this undisclosed restriction of Evans uniqueness. |
| u2.periodic | ruled | Same periodic specialization under plan.md section 14 and owner decision D3 (pending_decisions.md; docs/SPEC_CHANGES.md, 3 November 2026). |
| heq1 | source | PDE for the corresponding solution; the classical interpretation is the restriction flagged above. |
| heq1.t | source | Every time in the slab. |
| heq1 time-membership proof | typing | Limits the time quantifier to [0,T]. |
| heq1.x | source | Every spatial point. |
| heq2 | source | PDE for the corresponding solution; the classical interpretation is the restriction flagged above. |
| heq2.t | source | Every time in the slab. |
| heq2 time-membership proof | typing | Limits the time quantifier to [0,T]. |
| heq2.x | source | Every spatial point. |
| gradient coordinate i | typing | Fin d indexing the spatial gradient. |
| hT_eq | source | Common terminal datum after time reversal. |
| hT_eq.x | source | Every spatial point at T. |
| conclusion t | source | Every time on the slab. |
| conclusion t-membership proof | typing | Restricts conclusion to [0,T]. |
| conclusion x | source | Every torus point. |

## Definitions, vacuity, and mechanical checks

`C1PeriodicTest` has exactly `toFun`, `contDiff`, and `periodic`; its fields are itemized below. The body is a globally C1 real function on time times Euclidean space, spatially invariant under every integer translate. The carrier is the adopted cylinder-test model (owner decision D3 in `pending_decisions.md`, logged in `docs/SPEC_CHANGES.md`, 3 November 2026). Evaluation at `torusSection` is independent of representative because of periodicity; derivatives are periodic by differentiating translation identities. Thus `timeDeriv` and `spaceDeriv` evaluate genuine Frechet derivatives, not zero fallbacks. The fixed half-open-cell section is not an arbitrary-choice mathematical parameter. Real finite-dimensional scalar/vector carriers are appropriate. No compact-support, L-infinity-duality, vector-completeness or L1-weak-compactness trap occurs.

The read-only `python3 tools/mfg.py coherence` run on 2026-11-24 emitted no warning for this target or its statement closure. It exited 1 on unrelated project-wide problems. This was a check against cached exports, not a fresh compilation; neither the library nor challenge was rebuilt in this audit. Challenge and production signatures were compared textually and agree.
