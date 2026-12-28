# Fidelity comparison: Cylinder-First-Order-Lasry-Lions-Pairing

Auditor: codex. Date: 2026-11-24.

## Source premises and quantifiers (first pass)

Source premises recorded before reading the note statement or formalization.

GPV Chapter 1 §1.1.5, equation (1.23), printed p.13, within the proof of Theorem 1.3: fix positive finite T and two classical solutions (u1,m1),(u2,m2) of the MFG system (1.1)-(1.2), with periodic spatial boundary conditions (the identity is integrated on T^d). They have the same initial probability density and same terminal value. The model here has H(p)=|p|^2/2, diffusion epsilon, and a density coupling F. The strict Lasry-Lions monotonicity assumption is used for uniqueness after the identity, not for deriving the identity. Writing du=u1-u2 and dm=m1-m2, d/dt integral du dm = integral dm (|Du1|^2-|Du2|^2)/2 - integral Ddu dot (m1 Du1-m2 Du2) - integral (F1-F2)dm. All variables x and t in the equations are universally quantified. Integration in time gives an endpoint pairing identity; if endpoints coincide it is zero. Classical regularity justifies differentiation and integration by parts. No choice of constants or witnesses occurs. A formula for arbitrary H requires a separately justified algebraic generalization.

## Comparison and independent argument

Verdict: FAIL

The Lean identity is mathematically sound and agrees with the note's displayed algebra and challenge. The source attribution is not faithful as written: GPV (1.23) treats classical solutions with quadratic Hamiltonian and its actual gradient drift. This note allows arbitrary signed L1 weak densities and an entirely independent field named DpH0. It does not explain that GPV does not print this generalized weak identity, and lacks the `project-lemma` tag required by plan.md section 7. The source's diffusion cancellation permits a first-order specialization, but does not identify an arbitrary field as a Hamiltonian derivative. No relevant ruling was found in docs/SPEC_CHANGES.md; D3 approves the cylinder model, not that identification. The proposal referenced by the note is evidence of a repair to integrability, not a person's ruling.

Concrete counterexample to the derivative/source interpretation (not to the algebraic equality): set d=1, T=1, H0=0, F=0, DpH0(z,p)=1, u1=u2=0, m1=m2=m0=1. All displayed hypotheses hold. For any periodic C1 test, the spatial derivative has zero Haar integral and integrating its time derivative gives the boundary difference, so both weak equations hold. The drift has L-infinity norm 1. Nevertheless the actual momentum derivative of H0 is 0, not 1. These premises therefore do not characterize the Hamiltonian continuity equation that the notation and source suggest. Separately, setting DpH0=0 and m0=m1=m2=-1 satisfies the formal premises but is not a source probability-density solution. These examples demonstrate the scope mismatch without alleging a false algebraic theorem.

An independent proof explains how to retain this useful result as a project lemma: use phi=u1-u2 in the two weak equations. Terminal values vanish and initial boundary terms cancel. Each interior integrand is integrable because m_k is L1, time and spatial derivatives of phi are bounded on the finite periodic cylinder, and the drifts along u_k are L-infinity. Subtract the two integrals and negate. The two HJB identities substitute H0-F for the time derivatives, giving exactly the asserted combined integrand. This argument uses no relation between H0 and DpH0, no positivity, no monotonicity, and no classical derivative of m. That is precisely why the identity is valid beyond, and is not an exact formalization of, the cited model.

## Definitions and safety checks

The cylinder measure is restricted Lebesgue time measure on (0,T) times normalized Haar measure, not a normalized time average. The total mass is max(T,0). The T<=0 zero-measure case is explicitly disclosed in Fidelity and is not a hidden junk-integral defect; T=1 with the constant witnesses above shows genuine nonvacuity. All boundary products are integrable because boundary densities are L1 and C1 periodic tests are bounded on each compact spatial slice. The complete conclusion integrand is integrable as the almost-everywhere negative difference of two integrable weak-equation integrands. Separate terms involving H0 and F need not be integrable individually; the theorem integrates their combined cancellation, which is legitimate and accurately displayed in prose.

Definition bodies/carriers: C1PeriodicTest has exactly the three fields in the table; timeDeriv/spaceDeriv are real Frechet derivatives of that global C1 extension. The fixed cell section evaluates periodic functions and their periodic derivatives independently of representatives. It does not differentiate the discontinuous section, nor introduce Classical.choose or a fallback derivative. The field named DpH0 is not a definition of a derivative: its characterization verdict is FAIL for that interpretation, while its type is a well-formed arbitrary vector field. There are no division denominators or unproved nullary Prop hypotheses. Output is one exact equality, with no existential constant or witness dependence.

The statement is readable as a weak cross-testing lemma and does not claim density uniqueness. The known compact-support, L-infinity-duality, missing Banach structure and L1 weak-compactness traps do not arise. Read-only coherence on 2026-11-24 issued no warning for this target or its closure; it failed on unrelated global problems. This uses cached exports and is not a fresh build. Production (`lean/MFG/Uniqueness/TimeDependent.lean:162`) and the independent challenge were read and have the same signature.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason / ruling |
|---|---|---|
| d | standing | Finite spatial dimension and periodic domain. |
| T | ruled | All real T with explicitly disclosed empty cylinder for T<=0; concrete cylinder convention of plan.md section 14. |
| H0 | excess | Arbitrary time-dependent Hamiltonian in place of the quadratic printed source; not disclosed as a new project lemma. |
| DpH0 | excess | An independent vector field with no condition identifying it as the momentum derivative of H0. |
| F | source | Density coupling; the source explicitly says the local case is analogous to the nonlocal case. |
| u1 | source | First value function. |
| u2 | source | Second value function. |
| m1 | excess | Arbitrary real L1 weak density rather than a classical probability density; no project-lemma disclosure. |
| m2 | excess | Same unacknowledged expansion of source scope. |
| m0 | source | Common initial density, interpreted weakly in the equations. |
| hm1_int | standing | Genuine interior integrability; automatic for source classical functions on a compact slab. |
| hm2_int | standing | Same for the second density. |
| hm0_int | standing | Initial slice integrability. |
| hm1T_int | standing | First terminal slice integrability. |
| hm2T_int | standing | Second terminal slice integrability. |
| hDpH0_top | source | Bounded drift for each C1 test is automatic for source DpH(p)=p; in the expanded model it is an explicit additional condition. |
| hDpH0_top.u | source | Every periodic C1 test is quantified. |
| hDpH0_top.i | typing | Coordinate index Fin d. |
| hDpH0_top integration variable z | typing | Spacetime variable in the L-infinity condition. |
| hDpH0_top gradient index j | typing | Coordinate index of the tested gradient. |
| hT_eq | source | Common terminal value. |
| hT_eq.x | source | Every point of the spatial torus. |
| u1.toFun | typing | Real function on time times Euclidean space. |
| u1.contDiff | ruled | Global C1 carrier approved by D3 in pending_decisions.md and docs/SPEC_CHANGES.md, 3 November 2026. |
| u1.periodic | standing | For every time t, integer vector k and point x, spatial translation invariance. |
| u2.toFun | typing | Real function on time times Euclidean space. |
| u2.contDiff | ruled | Global C1 carrier approved by D3 in pending_decisions.md and docs/SPEC_CHANGES.md, 3 November 2026. |
| u2.periodic | standing | For every time t, integer vector k and point x, spatial translation invariance. |
| hDpH0_top.u.toFun | typing | Real function on time times Euclidean space. |
| hDpH0_top.u.contDiff | ruled | Global C1 carrier approved by D3 in pending_decisions.md and docs/SPEC_CHANGES.md, 3 November 2026. |
| hDpH0_top.u.periodic | standing | For every time t, integer vector k and point x, spatial translation invariance. |
| hFP1.phi.toFun | typing | Real function on time times Euclidean space. |
| hFP1.phi.contDiff | ruled | Global C1 carrier approved by D3 in pending_decisions.md and docs/SPEC_CHANGES.md, 3 November 2026. |
| hFP1.phi.periodic | standing | For every time t, integer vector k and point x, spatial translation invariance. |
| hFP2.phi.toFun | typing | Real function on time times Euclidean space. |
| hFP2.phi.contDiff | ruled | Global C1 carrier approved by D3 in pending_decisions.md and docs/SPEC_CHANGES.md, 3 November 2026. |
| hFP2.phi.periodic | standing | For every time t, integer vector k and point x, spatial translation invariance. |
| hHJB1 | source | Hamilton-Jacobi equation for the corresponding candidate, first-order case. |
| hHJB1.t | source | Every slab time. |
| hHJB1 time-membership proof | typing | Time belongs to [0,T]. |
| hHJB1.x | source | Every spatial point. |
| hFP1 | source | Weak integration-by-parts formulation of the corresponding continuity equation with initial and terminal data. |
| hFP1.phi | source | Every periodic C1 test; its three fields are listed separately. |
| hFP1 boundary integration x | typing | Spatial Haar integration variable. |
| hFP1 interior integration z | typing | Spacetime integration variable. |
| hFP1 sum index i | typing | All spatial coordinates. |
| hFP1 gradient index j | typing | Coordinates of the corresponding value-function gradient. |
| hHJB2 | source | Hamilton-Jacobi equation for the corresponding candidate, first-order case. |
| hHJB2.t | source | Every slab time. |
| hHJB2 time-membership proof | typing | Time belongs to [0,T]. |
| hHJB2.x | source | Every spatial point. |
| hFP2 | source | Weak integration-by-parts formulation of the corresponding continuity equation with initial and terminal data. |
| hFP2.phi | source | Every periodic C1 test; its three fields are listed separately. |
| hFP2 boundary integration x | typing | Spatial Haar integration variable. |
| hFP2 interior integration z | typing | Spacetime integration variable. |
| hFP2 sum index i | typing | All spatial coordinates. |
| hFP2 gradient index j | typing | Coordinates of the corresponding value-function gradient. |
| conclusion integration z | typing | Spacetime variable. |
| conclusion sum i | typing | Spatial flux contraction. |
| conclusion gradient j | typing | Spatial-gradient coordinates. |
