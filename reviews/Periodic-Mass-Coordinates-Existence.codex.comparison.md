# Fidelity comparison: Periodic-Mass-Coordinates-Existence

## Premises recorded before opening Lean or the challenge

Source status: the note has `sources: []`, the `project-lemma` tag, and explicitly says that no printed source states this result. There is no cited passage to reconstruct or verify in `literature/` (that directory is absent in this checkout). The appropriate rule is `plan.md` section 7, "Restricted statements and project lemmas". This is not an audit claiming correspondence to a published theorem. The mathematical contract below was reconstructed from the note before opening its Lean or challenge; an independent proof sketch follows in the completed comparison.

For every open preconnected I containing a specified base time t0 and every jointly smooth m,v on I times R, assume spatial period one for both functions, strict positivity of m, unit integral of m on [0,1] at every time, and the classical continuity equation everywhere in I times R. There must exist a single jointly smooth real lift X on that cylinder, with degree one, positive label derivative, m(t,X) X_a=1, X_t=v(t,X), and cumulative-mass identity integral_0^X m(t,x) dx = a + integral_t0^t m(tau,0)v(tau,0) dtau, simultaneously for all t in I and all real labels a. The witness may depend on I,t0,m,v; the cumulative identity fixes its normalization.

## Binder and hypothesis inventory

Substantive rows are licensed by the explicit project-lemma rule, not attributed to a printed source. The proof sketch below verifies this chosen mathematical contract. Output conditions are listed as conclusions, not confused with input hypotheses.

| Binder or hypothesis | Classification | Meaning |
|---|---|---|
| `I : Set ℝ` | ruled (plan.md section 7, project-lemma rule) | Time set. |
| `hI : IsOpen I` | ruled (plan.md section 7, project-lemma rule) | Open time domain. |
| `hI_conn : IsPreconnected I` | ruled (plan.md section 7, project-lemma rule) | Interval property; ensures all times between t0 and t lie in I. |
| `t₀ : ℝ` | ruled (plan.md section 7, project-lemma rule) | Specified base time. |
| `ht₀ : t₀ ∈ I` | ruled (plan.md section 7, project-lemma rule) | Nonempty time interval and valid base point. |
| `m : ℝ → ℝ → ℝ` | ruled (plan.md section 7, project-lemma rule) | Density. |
| `v : ℝ → ℝ → ℝ` | ruled (plan.md section 7, project-lemma rule) | Velocity. |
| `hm` | ruled (plan.md section 7, project-lemma rule) | Joint C-infinity regularity of m on I times R. |
| `hv` | ruled (plan.md section 7, project-lemma rule) | Joint C-infinity regularity of v on I times R. |
| `hm_per` | ruled (plan.md section 7, project-lemma rule) | Spatial period one for m. |
| `hv_per` | ruled (plan.md section 7, project-lemma rule) | Spatial period one for v, explicitly stated even though the proof does not use it. |
| `hm_pos` | ruled (plan.md section 7, project-lemma rule) | Strict positivity of m everywhere in the cylinder. |
| `hm_mass` | ruled (plan.md section 7, project-lemma rule) | Integral of m on [0,1] equals one at each time. |
| `hCE` | ruled (plan.md section 7, project-lemma rule) | Classical continuity equation on the cylinder. |
| `t` in `hm_per` | ruled (plan.md section 7, project-lemma rule) | Every real time. |
| `t ∈ I` in `hm_per` | ruled (plan.md section 7, project-lemma rule) | Hypothesis restricted to the time interval. |
| `t` in `hv_per` | ruled (plan.md section 7, project-lemma rule) | Every real time. |
| `t ∈ I` in `hv_per` | ruled (plan.md section 7, project-lemma rule) | Hypothesis restricted to the time interval. |
| `t` in `hm_pos` | ruled (plan.md section 7, project-lemma rule) | Every real time. |
| `t ∈ I` in `hm_pos` | ruled (plan.md section 7, project-lemma rule) | Hypothesis restricted to the time interval. |
| `t` in `hm_mass` | ruled (plan.md section 7, project-lemma rule) | Every real time. |
| `t ∈ I` in `hm_mass` | ruled (plan.md section 7, project-lemma rule) | Hypothesis restricted to the time interval. |
| `t` in `hCE` | ruled (plan.md section 7, project-lemma rule) | Every real time. |
| `t ∈ I` in `hCE` | ruled (plan.md section 7, project-lemma rule) | Hypothesis restricted to the time interval. |
| `x` in `hm_pos` | ruled (plan.md section 7, project-lemma rule) | Every real spatial point. |
| `x` in `hm_mass` | typing | Integration variable on [0,1]. |
| `x` in `hCE` | ruled (plan.md section 7, project-lemma rule) | Every spatial point. |
| `τ` in `hCE` | typing | Time variable differentiated at t. |
| `y` in `hCE` | typing | Spatial variable differentiated at x. |
| `∃ X : ℝ → ℝ → ℝ` | ruled (plan.md section 7, project-lemma rule) | One common witness for all output properties. |
| `ContDiffOn ℝ ∞ (uncurry X) (I ×ˢ univ)` in output | ruled (plan.md section 7, project-lemma rule) | Joint smoothness is proved, not assumed. |
| `t` in output property 1 | ruled (plan.md section 7, project-lemma rule) | Every real time for degree-one lift. |
| `t ∈ I` in output property 1 | ruled (plan.md section 7, project-lemma rule) | Output restricted to I. |
| `a` in output property 1 | ruled (plan.md section 7, project-lemma rule) | Every real label for the same witness X. |
| `t` in output property 2 | ruled (plan.md section 7, project-lemma rule) | Every real time for positive label derivative. |
| `t ∈ I` in output property 2 | ruled (plan.md section 7, project-lemma rule) | Output restricted to I. |
| `a` in output property 2 | ruled (plan.md section 7, project-lemma rule) | Every real label for the same witness X. |
| `t` in output property 3 | ruled (plan.md section 7, project-lemma rule) | Every real time for Jacobian identity. |
| `t ∈ I` in output property 3 | ruled (plan.md section 7, project-lemma rule) | Output restricted to I. |
| `a` in output property 3 | ruled (plan.md section 7, project-lemma rule) | Every real label for the same witness X. |
| `t` in output property 4 | ruled (plan.md section 7, project-lemma rule) | Every real time for velocity identity. |
| `t ∈ I` in output property 4 | ruled (plan.md section 7, project-lemma rule) | Output restricted to I. |
| `a` in output property 4 | ruled (plan.md section 7, project-lemma rule) | Every real label for the same witness X. |
| `t` in output property 5 | ruled (plan.md section 7, project-lemma rule) | Every real time for cumulative-mass identity. |
| `t ∈ I` in output property 5 | ruled (plan.md section 7, project-lemma rule) | Output restricted to I. |
| `a` in output property 5 | ruled (plan.md section 7, project-lemma rule) | Every real label for the same witness X. |
| `τ` in output property 4 | typing | Time variable of the derivative of X. |
| `x` in the cumulative integral | typing | Spatial integration variable from zero to X(t,a), with orientation. |
| `τ` in the flux integral | typing | Time integration variable from t0 to t, with orientation. |
| Private `Transport.I` | ruled (plan.md section 7, project-lemma rule) | Proof-only record field: same I; no extra premise. |
| Private `Transport.hI_open` | ruled (plan.md section 7, project-lemma rule) | Proof-only record field: same hI; no extra premise. |
| Private `Transport.hI_conn` | ruled (plan.md section 7, project-lemma rule) | Proof-only record field: same hI_conn; no extra premise. |
| Private `Transport.m` | ruled (plan.md section 7, project-lemma rule) | Proof-only record field: same m; no extra premise. |
| Private `Transport.v` | ruled (plan.md section 7, project-lemma rule) | Proof-only record field: same v; no extra premise. |
| Private `Transport.hm_smooth` | ruled (plan.md section 7, project-lemma rule) | Proof-only record field: same hm; no extra premise. |
| Private `Transport.hv_smooth` | ruled (plan.md section 7, project-lemma rule) | Proof-only record field: same hv; no extra premise. |
| Private `Transport.hm_per` | ruled (plan.md section 7, project-lemma rule) | Proof-only record field: same hm_per; no extra premise. |
| Private `Transport.hm_pos` | ruled (plan.md section 7, project-lemma rule) | Proof-only record field: same hm_pos; no extra premise. |
| Private `Transport.hm_mass` | ruled (plan.md section 7, project-lemma rule) | Proof-only record field: same hm_mass; no extra premise. |
| Private `Transport.hCE` | ruled (plan.md section 7, project-lemma rule) | Proof-only record field: same hCE, with dt/dx notation; no extra premise. |

## Comparison and independent proof

Verdict: PASS — a single smooth normalized mass-coordinate lift with all five advertised properties is concluded, from the explicitly printed smooth positive periodic continuity-flow assumptions.

No printed result is cited; the note declares its project-lemma status and its precise smooth setting. The Statement agrees with `lean/PDEBase/FokkerPlanck/PeriodicMassCoordinates.lean:462`. The theorem's complete header and conclusion are textually identical to `Challenges/PDEBase/FokkerPlanck/PeriodicMassCoordinates.lean:28`. The existential quantifier precedes all time and label quantifiers, so this is one jointly smooth X, not a separately selected inverse at each point without compatibility. The output includes strict positivity, not merely nonzero derivative, and the cumulative-mass normalization with a plus sign on the flux integral. `IsPreconnected I` on R gives an interval, while `ht₀` rules out an empty interval. The periodicity hypothesis for v is explicitly present in both note and Lean; its redundancy is acknowledged in Fidelity and does not conceal an unprinted restriction.

Here is an independent existence argument. Define

    M(t,x) = integral_0^x m(t,y) dy,
    c(t) = integral_t0^t m(tau,0)v(tau,0) dtau.

Local differentiation under the integral makes M jointly smooth. For any t in I, positivity gives M_x=m>0, and spatial periodicity with unit mass gives M(t,x+1)=M(t,x)+1. Thus M(t,-) is strictly increasing, and translation by integers makes its limits plus and minus infinity. It is a bijection of R. Define X(t,a) uniquely by M(t,X(t,a))=a+c(t).

The whole closed segment between t0 and t lies in I, so the flux integrand is smooth on that segment, c is smooth locally in I, and c'(t)=m(t,0)v(t,0). The continuity equation integrated in x yields

    M_t(t,x) = -m(t,x)v(t,x) + m(t,0)v(t,0).

The map (t,x)->(t,M(t,x)-c(t)) has a triangular differential with nonzero determinant m(t,x). The inverse function theorem makes its local inverse smooth. Uniqueness of the inverse in each time slice makes these local inverses agree, giving a single jointly smooth X on I times R. Translation of M and uniqueness give X(t,a+1)=X(t,a)+1. Differentiation in a gives m(t,X)X_a=1 and hence X_a>0. Differentiation in t, followed by the formula for M_t and c', gives m(t,X)(X_t-v(t,X))=0; positivity gives the flow equation. The defining inverse equation is exactly the final integral identity. This proves all conclusions without assuming existence of a flow or the desired coordinate identities.

The witness depends on I,m,v,t0 and is uniquely determined on I times R by the cumulative equation. It is independent of a later choice of t or a. No uniform Lipschitz constant or positive lower bound valid for all time is required: compactness and positivity are used locally. There is no hidden time-dependent additive choice beyond the specified c(t). For a different base time the label origin can change, exactly as the displayed normalization allows.

## Bundles, definitions, vacuity, and junk values

The public statement is unbundled. The proof internally builds the private `MassCoord.Transport` record at `lean/PDEBase/FokkerPlanck/PeriodicMassCoordinates.lean:263`; all eleven fields are inventoried above. It has no inverse-existence, smooth-flow, energy, or fixed-Prop assumption. Its hCE unfolds through `MassCoord.dt` and `MassCoord.dx` to the public continuity equation. It omits hv_per because that premise is not needed for this construction. The absence of that field strengthens the internal result; it does not weaken the public target.

The cumulative mass has the exact integral body, real carrier, no quotient representatives, and no arbitrary choice. Its unique inverse characterizes the desired coordinates, not just some function compatible with selected identities. The implementation at `lean/PDEBase/FokkerPlanck/PeriodicMassCoordinates.lean:383` uses `Classical.choose` from surjectivity at times in I. Strict monotonicity ensures that every such choice is the same real inverse value. The fallback X(t,a)=a outside I is unrestricted by the conclusion and cannot affect derivatives at interior times because I is open. Thus the inverse construction passes the body, carrier, representative-independence, characterization, and arbitrary-choice checks. It is not a zero-fallback proof of existence.

Every spatial integral is over a finite real interval where m(t,-) is continuous, including negatively oriented intervals when X(t,a)<0. Every flux integral is over a compact segment inside I. They are genuine integrable expressions; no integral default is used. All derivatives appearing in the hypotheses or conclusions are ordinary derivatives at interior points of the relevant open cylinder. In particular smoothness is joint, encoded by `Function.uncurry`, and infinity is the smoothness order, not a finite-dimensional convention or a zero-valued dimension.

A useful nonstationary witness is I=R, m=1, v=c for a real constant c, arbitrary t0, and X(t,a)=a+c(t-t0). Its cumulative identity has exactly the plus sign in the target and verifies every output condition. The m=1,v=0 identity lift is another witness. No endpoint outside I is claimed, and t=t0 is included with zero flux integral. Unbounded open intervals cause no integrability issue because only finite endpoint intervals are integrated.

This is an actual global-in-label existence theorem with joint smoothness and normalization, not a dictionary lemma standing in for existence. The known compact-support, scalar-duality, vector-target, and L1 compactness traps do not enter the concrete inverse-function argument.

## Mechanical evidence

`mfg.py coherence` explicitly warned: `Periodic-Mass-Coordinates-Existence is proved, but task CONTINUITY-EQUATION-PERIODIC-MASS-COORDINATES is claimed`. This is a task-status inconsistency, not a missing mathematical premise. The command also reported a stale `docs/ledger.csv` and an aggregate backlog of 379 upstream declarations without notes; its exit status was 1 for the stale ledger. It emitted no fixed zero-argument Prop warning for this declaration. Records were left unchanged, as requested. The private-record fields and choice construction were read directly, in addition to the exact public signature/challenge comparison. No new build or kernel replay is claimed, and no other system's comparison was read.


Form validation: `mfg.py audit-form` accepted this comparison with PASS; the required verdict line, binder table, classifications, ruling references, and relative-path form passed.
