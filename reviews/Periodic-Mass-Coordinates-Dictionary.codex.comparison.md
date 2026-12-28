# Fidelity comparison: Periodic-Mass-Coordinates-Dictionary

## Premises recorded before opening Lean or the challenge

Source status: the note has `sources: []`, the `project-lemma` tag, and explicitly says that no printed source states this result. There is no cited passage to reconstruct or verify in `literature/` (that directory is absent in this checkout). The appropriate rule is `plan.md` section 7, "Restricted statements and project lemmas". This is not an audit claiming correspondence to a published theorem. The mathematical contract below was reconstructed from the note before opening its Lean or challenge; an independent proof sketch follows in the completed comparison.

For every open I, a jointly smooth lift X, and continuous density m on I times R, assume periodicity in space of m and v at each time, the degree-one lift identity, m(t,X) X_a=1, and X_t=v(t,X). For every t in I, conclude periodicity of s=X_a and w=v(t,X), equality s_t=w_a at every label, m(t,X)=1/s, and equality of the Eulerian density-weighted and label-space integrals for every continuous periodic real test function. Positivity must follow from the lift and Jacobian hypotheses rather than be silently assumed.

## Binder and hypothesis inventory

Substantive rows are licensed by the explicit project-lemma rule, not attributed to a printed source. The proof sketch below verifies this chosen mathematical contract. Output conditions are listed as conclusions, not confused with input hypotheses.

| Binder or hypothesis | Classification | Meaning |
|---|---|---|
| `I : Set ℝ` | ruled (plan.md section 7, project-lemma rule) | Time domain. |
| `hI : IsOpen I` | ruled (plan.md section 7, project-lemma rule) | Open time domain. |
| `m : ℝ → ℝ → ℝ` | ruled (plan.md section 7, project-lemma rule) | Density. |
| `v : ℝ → ℝ → ℝ` | ruled (plan.md section 7, project-lemma rule) | Velocity. |
| `X : ℝ → ℝ → ℝ` | ruled (plan.md section 7, project-lemma rule) | Given coordinate lift. |
| `hX` | ruled (plan.md section 7, project-lemma rule) | Joint C-infinity regularity of X on I times R. |
| `hm_cont` | ruled (plan.md section 7, project-lemma rule) | Joint continuity of m on I times R. |
| `hm_per` | ruled (plan.md section 7, project-lemma rule) | Period one for every m(t,-). |
| `hv_per` | ruled (plan.md section 7, project-lemma rule) | Period one for every v(t,-). |
| `hX_lift` | ruled (plan.md section 7, project-lemma rule) | Degree-one lift at each time and label. |
| `hX_jac` | ruled (plan.md section 7, project-lemma rule) | m(t,X(t,a))*X_a(t,a)=1. |
| `hX_vel` | ruled (plan.md section 7, project-lemma rule) | X_t(t,a)=v(t,X(t,a)). |
| `t` in `hm_per` | ruled (plan.md section 7, project-lemma rule) | Every real time. |
| `t ∈ I` in `hm_per` | ruled (plan.md section 7, project-lemma rule) | Restriction to the time domain. |
| `t` in `hv_per` | ruled (plan.md section 7, project-lemma rule) | Every real time. |
| `t ∈ I` in `hv_per` | ruled (plan.md section 7, project-lemma rule) | Restriction to the time domain. |
| `t` in `hX_lift` | ruled (plan.md section 7, project-lemma rule) | Every real time. |
| `t ∈ I` in `hX_lift` | ruled (plan.md section 7, project-lemma rule) | Restriction to the time domain. |
| `t` in `hX_jac` | ruled (plan.md section 7, project-lemma rule) | Every real time. |
| `t ∈ I` in `hX_jac` | ruled (plan.md section 7, project-lemma rule) | Restriction to the time domain. |
| `t` in `hX_vel` | ruled (plan.md section 7, project-lemma rule) | Every real time. |
| `t ∈ I` in `hX_vel` | ruled (plan.md section 7, project-lemma rule) | Restriction to the time domain. |
| `a` in `hX_lift` | ruled (plan.md section 7, project-lemma rule) | Every real label. |
| `a` in `hX_jac` | ruled (plan.md section 7, project-lemma rule) | Every real label. |
| `a` in `hX_vel` | ruled (plan.md section 7, project-lemma rule) | Every real label. |
| `τ` in the derivative in `hX_vel` | typing | Dummy time argument. |
| `t` in conclusion 1 | ruled (plan.md section 7, project-lemma rule) | Every real time for periodicity of X_a. |
| `t ∈ I` in conclusion 1 | ruled (plan.md section 7, project-lemma rule) | Conclusion restricted to the time domain. |
| `t` in conclusion 2 | ruled (plan.md section 7, project-lemma rule) | Every real time for periodicity of v(t,X). |
| `t ∈ I` in conclusion 2 | ruled (plan.md section 7, project-lemma rule) | Conclusion restricted to the time domain. |
| `t` in conclusion 3 | ruled (plan.md section 7, project-lemma rule) | Every real time for mixed-partial identity. |
| `t ∈ I` in conclusion 3 | ruled (plan.md section 7, project-lemma rule) | Conclusion restricted to the time domain. |
| `t` in conclusion 4 | ruled (plan.md section 7, project-lemma rule) | Every real time for reciprocal density identity. |
| `t ∈ I` in conclusion 4 | ruled (plan.md section 7, project-lemma rule) | Conclusion restricted to the time domain. |
| `t` in conclusion 5 | ruled (plan.md section 7, project-lemma rule) | Every real time for change-of-variables identity. |
| `t ∈ I` in conclusion 5 | ruled (plan.md section 7, project-lemma rule) | Conclusion restricted to the time domain. |
| `a` in the periodic function of conclusion 2 | typing | Label argument of w(t,-). |
| `a` quantified in conclusion 3 | ruled (plan.md section 7, project-lemma rule) | Mixed-partial identity for every label. |
| `τ` in conclusion 3 | typing | Time argument of X_a. |
| `b` in conclusion 3 | typing | Spatial argument of v(t,X(t,-)). |
| `a` quantified in conclusion 4 | ruled (plan.md section 7, project-lemma rule) | Reciprocal identity for every label. |
| `φ : ℝ → ℝ` in conclusion 5 | ruled (plan.md section 7, project-lemma rule) | Every real test function. |
| `Continuous φ` in conclusion 5 | ruled (plan.md section 7, project-lemma rule) | Continuity of the test function. |
| `Function.Periodic φ 1` in conclusion 5 | ruled (plan.md section 7, project-lemma rule) | Period one of the test function. |
| `x` in the left integral | typing | Eulerian integration variable. |
| `a` in the right integral | typing | Label integration variable. |

## Comparison and independent proof

Verdict: PASS — all parts of the printed dictionary follow from its explicit lift, Jacobian, regularity, and velocity hypotheses; no positivity or continuity-equation hypothesis is hidden.

This is an explicitly identified project lemma, not a claimed transcription of a printed theorem. The Statement and `lean/PDEBase/FokkerPlanck/PeriodicMassCoordinates.lean:489` agree. The two periodicity conclusions are separate conjuncts in Lean but one numbered item in the note; the other three items agree exactly, including the quantifier over every continuous periodic real test function. The target's declaration header and conclusion are textually identical to `Challenges/PDEBase/FokkerPlanck/PeriodicMassCoordinates.lean:51`. No project-defined structure appears in this statement. In particular a regularity theorem or a continuity equation is not smuggled into a bundle.

Independent proof of the five Lean conjuncts:

1. Differentiate X(t,a+1)=X(t,a)+1 in a to obtain periodicity of s=X_a. Smoothness ensures both derivatives are ordinary derivatives.
2. Periodicity of v and the lift property give v(t,X(t,a+1))=v(t,X(t,a)).
3. Smoothness gives X_at=X_ta. Since the entire label function X_t(t,-) equals v(t,X(t,-)), its label derivative is the right side asserted. Separate smoothness of v is unnecessary: this composition is the smooth function X_t.
4. From m(t,X)*s=1, both factors are nonzero and m(t,X)=s^(-1).
5. Fix t and let F(x)=φ(x)m(t,x), which is continuous and periodic. Substitution with the smooth degree-one lift gives integral_0^1 F = integral_0^1 F(X)X_a. The Jacobian relation simplifies the last integrand to φ(X). This also follows directly by composing an antiderivative of F with X and using X(1)=X(0)+1 and periodicity of F.

The note's assertion that separate positivity and unit mass are unnecessary has substance. For fixed t, the Jacobian relation makes the continuous derivative X_a nowhere zero. Its sign is constant on the connected real label line, and the mean value theorem between 0 and 1 gives a point where X_a=1, so X_a is positive everywhere. The continuous function X(a)-a is periodic and bounded, hence X is onto R. Thus m is positive everywhere, and conclusion 5 with φ=1 gives unit mass. Locally the jointly smooth map (t,a)->(t,X(t,a)) has invertible Jacobian; its inverse shows m=1/X_a and v=X_t in these coordinates are smooth on the cylinder. Differentiating m(t,X)X_a=1 and using X_t=v(t,X) yields the continuity equation. Consequently the explanatory claim that this dictionary encodes the density and transport structure does not depend on a missing regularity hypothesis on v.

There are no existential constants or witnesses. The identities hold simultaneously for every admissible time and label, and the change-of-variables equality holds for every test function. Neither X nor m may be selected after seeing φ.

## Definitions, vacuity, junk values, and scope

The definitions s=X_a and w=v(t,X) have the correct bodies, real carriers, and exact mathematical meanings, with no quotient representatives or arbitrary choices. `Function.Periodic f 1` means f(x+1)=f(x), not equality almost everywhere. `Function.uncurry` expresses joint regularity, not a new restriction. The reciprocal in conclusion 4 never uses 0 inverse: `hX_jac` forbids zero derivative. Time derivatives at t in I and the mixed partials are classical because the time domain is open and X is smooth. The right-side derivative involving v is genuine by its equality to the label derivative of X_t, even without a global regularity premise on v.

Both integrands in conclusion 5 are continuous on the unit interval. Thus there is no zero fallback for a nonintegrable integral. I=R, m=1, v=c, X(t,a)=a+c*t supplies a nonempty, nonstationary family satisfying every hypothesis. Empty I is harmless but not the only instance. Connectedness of I is unnecessary because the conclusions are local in time or fixed-time spatial identities. No time boundary points outside I are claimed.

The theorem provides the entire dictionary advertised, including the integral transformation; it does not stand in for existence of mass coordinates. Its scalar, smooth, concrete formulation introduces no compact-support ambiguity, L-infinity duality assertion, vector-valued target issue, or L1 compactness claim.

## Mechanical evidence

`mfg.py coherence` reported no warning naming this statement, including no zero-argument Prop in its closure. Its exit status 1 came from the out-of-date ledger; the additional output concerned a still-claimed task for Periodic-Mass-Coordinates-Existence and the aggregate backlog of 379 unnoted upstream declarations. Records were not changed. The implementation uses genuine mixed-partial and substitution lemmas, and its signature matches the standalone Mathlib-only challenge. No fresh kernel replay or reading of other systems' comparisons was performed.


Form validation: `mfg.py audit-form` accepted this comparison with PASS; the required verdict line, binder table, classifications, ruling references, and relative-path form passed.
