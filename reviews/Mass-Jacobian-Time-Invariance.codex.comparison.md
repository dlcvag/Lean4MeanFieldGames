# Fidelity comparison: Mass-Jacobian-Time-Invariance

## Premises recorded before opening Lean or the challenge

Source status: the note has `sources: []`, the `project-lemma` tag, and explicitly says that no printed source states this result. There is no cited passage to reconstruct or verify in `literature/` (that directory is absent in this checkout). The appropriate rule is `plan.md` section 7, "Restricted statements and project lemmas". This is not an audit claiming correspondence to a published theorem. The mathematical contract below was reconstructed from the note before opening its Lean or challenge; an independent proof sketch follows in the completed comparison.

For every open subset I of R and every three jointly C^2 real functions m,v,X on I times R, assume the classical continuity equation at every (t,x) with t in I and the flow equation X_t(t,a)=v(t,X(t,a)) for every label a. At every such (t,a), the ordinary time derivative of m(t,X(t,a)) X_a(t,a) is zero. No connectedness, positive density, invertible flow, or mass normalization is needed for this local derivative identity.

## Binder and hypothesis inventory

Because there is no claimed printed source, substantive data and assumptions are classified by the project-lemma ruling in section 7, with the independent proof below. Dummy variables of expressions impose no extra assumptions.

| Binder or hypothesis | Classification | Meaning |
|---|---|---|
| `I : Set ℝ` | ruled (plan.md section 7, project-lemma rule) | Arbitrary time set. |
| `hI : IsOpen I` | ruled (plan.md section 7, project-lemma rule) | Time derivatives taken at interior points. |
| `m : ℝ → ℝ → ℝ` | ruled (plan.md section 7, project-lemma rule) | Density function. |
| `v : ℝ → ℝ → ℝ` | ruled (plan.md section 7, project-lemma rule) | Velocity function. |
| `X : ℝ → ℝ → ℝ` | ruled (plan.md section 7, project-lemma rule) | Flow in time and label. |
| `hm : ContDiffOn ℝ 2 (uncurry m) (I ×ˢ univ)` | ruled (plan.md section 7, project-lemma rule) | Joint C^2 density on the open cylinder. |
| `hv : ContDiffOn ℝ 2 (uncurry v) (I ×ˢ univ)` | ruled (plan.md section 7, project-lemma rule) | Joint C^2 velocity on that cylinder. |
| `hX : ContDiffOn ℝ 2 (uncurry X) (I ×ˢ univ)` | ruled (plan.md section 7, project-lemma rule) | Joint C^2 flow on that cylinder. |
| `hCE` | ruled (plan.md section 7, project-lemma rule) | Classical continuity equation m_t+(mv)_x=0. |
| `t` in `hCE` | ruled (plan.md section 7, project-lemma rule) | Every real time. |
| `t ∈ I` in `hCE` | ruled (plan.md section 7, project-lemma rule) | Equation restricted to I. |
| `x` in `hCE` | ruled (plan.md section 7, project-lemma rule) | Every real spatial point. |
| `τ` in the time derivative in `hCE` | typing | Dummy time variable. |
| `y` in the spatial derivative in `hCE` | typing | Dummy spatial variable. |
| `hvel` | ruled (plan.md section 7, project-lemma rule) | Flow equation X_t=v(t,X). |
| `t` in `hvel` | ruled (plan.md section 7, project-lemma rule) | Every real time. |
| `t ∈ I` in `hvel` | ruled (plan.md section 7, project-lemma rule) | Flow equation restricted to I. |
| `a` in `hvel` | ruled (plan.md section 7, project-lemma rule) | Every real label. |
| `τ` in `hvel` | typing | Variable differentiated in time. |
| `t : ℝ` after `hvel` | ruled (plan.md section 7, project-lemma rule) | Arbitrary evaluation time. |
| `ht : t ∈ I` | ruled (plan.md section 7, project-lemma rule) | Evaluation time in the open time domain. |
| `a : ℝ` after `ht` | ruled (plan.md section 7, project-lemma rule) | Arbitrary label at which the conclusion is evaluated. |
| `τ` in the conclusion | typing | Time variable of the entire Jacobian-weighted composition. |

## Comparison and independent proof

Verdict: PASS — the local time-derivative identity is mathematically valid and exactly matches both the note's Statement and its challenge.

The note is an explicitly unsourced project lemma. `lean/PDEBase/FokkerPlanck/PeriodicMassCoordinates.lean:538` and `Challenges/PDEBase/FokkerPlanck/PeriodicMassCoordinates.lean:70` are textually identical through their conclusions. Both differentiate the entire function tau -> m(tau,X(tau,a))*deriv(X tau)(a), with a fixed label and t in I. Joint regularity is expressed by `Function.uncurry`, not merely separate differentiability. The continuity equation quantifies over every spatial point, so it can be evaluated at X(t,a). The flow equation also holds for every label, so it can be differentiated in the label variable. Neither equation is assumed only at the final evaluation point. There is no project bundle or hidden proposition in the target.

Independently, write J=X_a. Joint C^2 regularity and openness give the product rule, the chain rule, and equality of mixed derivatives. At (t,a),

    d_t [m(t,X) J] = [m_t(t,X)+m_x(t,X)X_t] J + m(t,X) X_at,
    X_at = X_ta = v_x(t,X) J.

Substitution of X_t=v(t,X) and expansion of (mv)_x yield

    d_t [m(t,X) J] = [m_t + m_x*v + m*v_x](t,X) J = 0.

This needs no division by J and no invertibility or positive-density assumption. It proves exactly the universal derivative statement, rather than assuming its conservation law. There are no existential constants or witnesses. An integration constant, if one subsequently derives componentwise conservation, may depend on the label and on the connected component of I; the target claims no global common constant.

## Definitions, vacuity, junk values, and scope

The target uses explicit standard derivatives rather than custom predicates. The proof's `MassCoord.dt` and `MassCoord.dx` at `lean/PDEBase/FokkerPlanck/PeriodicMassCoordinates.lean:45` and line 49 mean the time and space slice derivatives, respectively: correct bodies and real carriers, no representatives, exact characterizations, and no arbitrary choices. They are proof notation and do not hide additional public hypotheses. Since I times R is open, C^2-within that cylinder is ordinary local C^2 regularity there. In particular J is C^1 locally, and the derivative of the product in the conclusion exists classically. No derivative is being assigned a default value, and no integral or denominator occurs.

For satisfiability take I=R, m=1, v=c and X(t,a)=a+c*t. The product is 1 and the time derivative is genuinely zero. Even m=1, v=0, X=0 is admissible; its zero Jacobian is a legitimate degenerate-flow case, not a contradiction in the hypotheses. Empty I has no evaluation point ht and makes the universally quantified theorem trivially true, but nonempty examples establish nonvacuity.

The phrase in Why it matters that the relation holds “at all times once it holds at one” must be understood on a connected time component (as in the linked existence theorem). The actual Statement concludes only a zero derivative. This distinction matters: on I=(-2,-1) union (1,2), let m=1, v=0, and X(t,a)=a on the first component and 2a on the second. The hypotheses and zero-derivative conclusion hold, while the Jacobian-weighted density is 1 and 2 on the two components. No across-component constancy is certified by this PASS. This is a scope clarification of the motivation, not a counterexample to the audited Statement.

The concrete scalar statement is readable and proves the advertised differential identity. It does not assert a converse existence theorem or silently impose normalization. No compact-support, L-infinity duality, vector-target, or L1 weak-compactness argument is used.

## Mechanical evidence

`mfg.py coherence` emitted no warning naming this statement and no fixed zero-argument Prop warning. It exited 1 for the stale ledger, and also reported the still-claimed task of Periodic-Mass-Coordinates-Existence and the aggregate 379-upstream-note backlog. Records were left untouched. The current proof text confirms the use of C^1 product/chain rules and C^2 mixed-partial symmetry; this is a fidelity audit, not a fresh kernel replay. No other system's comparison was read.


Form validation: `mfg.py audit-form` accepted this comparison with PASS; the required verdict line, binder table, classifications, ruling references, and relative-path form passed.
