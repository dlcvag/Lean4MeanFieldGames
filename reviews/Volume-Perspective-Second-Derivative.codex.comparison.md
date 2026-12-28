# Fidelity comparison: Volume-Perspective-Second-Derivative

## Premises recorded before opening Lean or the challenge

Source status: the note has `sources: []`, the `project-lemma` tag, and explicitly says that no printed source states this result. There is no cited passage to reconstruct or verify in `literature/` (that directory is absent in this checkout). The appropriate rule is `plan.md` section 7, "Restricted statements and project lemmas". This is not an audit claiming correspondence to a published theorem. The mathematical contract below was reconstructed from the note before opening its Lean or challenge; an independent proof sketch follows in the completed comparison.

For every real function U of class C^2 on the open positive half-line, and every positive real s, define V(u)=u U(1/u). The conclusion is Vdoubleprime(s)=s^(-3) Udoubleprime(1/s). Smoothness is required only near positive arguments, and neither convexity nor behavior at zero or negative arguments is stipulated.

## Binder and hypothesis inventory

The mathematical premises of this explicitly unsourced project lemma are classified under the project-lemma ruling, not as premises attributed to a nonexistent source. Rows for local expression variables describe notation, not additional assumptions.

| Binder or hypothesis | Classification | Meaning |
|---|---|---|
| `U : ℝ → ℝ` | ruled (plan.md section 7, project-lemma rule) | Arbitrary real energy density. |
| `hU : ContDiffOn ℝ 2 U (Ioi 0)` | ruled (plan.md section 7, project-lemma rule) | C^2 on the positive open half-line. |
| `s : ℝ` | ruled (plan.md section 7, project-lemma rule) | Point of evaluation. |
| `hs : 0 < s` | ruled (plan.md section 7, project-lemma rule) | Strict positivity, not nonnegativity. |
| `s` bound in `fun s ↦ s * U (1 / s)` | typing | Dummy argument of V; distinct from the evaluation point. |

## Comparison and independent proof

Verdict: PASS — the formula has the correct power, reciprocal argument, domain, and differentiability assumptions.

The note explicitly claims an unsourced project calculus lemma, so no printed theorem is being replaced by a restricted case. Its Statement agrees with `lean/PDEBase/FokkerPlanck/QuantileGeodesicConvexity.lean:75` and `Challenges/PDEBase/FokkerPlanck/QuantileGeodesicConvexity.lean:38`. Those two declaration headers and conclusions are textually identical. In particular `s ^ (-3 : ℤ)` is the real integer power 1/s^3, not natural-number subtraction producing exponent zero. The right-hand derivative is U'' evaluated at 1/s; the left is the second derivative of the whole perspective, evaluated at s. No hypothesis of convexity has been added, and there is no project bundle or hidden section variable.

Independently, in a positive neighborhood of s set r=1/s. Product and chain rules give

    V'(s) = U(1/s) - U'(1/s)/s,
    V''(s) = -U'(1/s)/s^2 + U''(1/s)/s^3 + U'(1/s)/s^2
           = U''(1/s)/s^3.

The cancellation proves the advertised formula for every U and positive s. There are no existential witnesses or constants. Values depend only on the germ of U at 1/s and the evaluation point s. The mathematical interpretation of convexity mentioned in Why it matters also follows: reciprocal substitution covers all positive arguments and the factor s^(-3) is positive.

## Definitions, vacuity, junk values, and scope

For the inline definition V(u)=u*U(1/u): body — correct perspective; carrier — real function, with the assertion restricted to positive u; representatives — none; characterization — exact formula, not merely a property compatible with the perspective; arbitrary choice — none. Lean's total extension at zero uses 1/0=0 and consequently V(0)=0, but this extension is irrelevant to the derivatives at a strictly positive point. Both the evaluation point and its reciprocal have positive open neighborhoods on which U is C^2. Thus `deriv (deriv U)` and the two derivatives of V have their classical values. No integrals occur.

A nontrivial satisfiable instance is U(r)=r^2, s>0. Then V(s)=1/s and both sides are 2/s^3. U constant or affine gives zero second derivative for the ordinary mathematical reason. The positivity endpoint cannot be included for arbitrary U: for U(r)=r^2 the positive perspective 1/s is singular at zero, regardless of Lean's assigned value there. Smoothness on negative arguments is unnecessary. The result is a readable scalar calculus identity and includes its full stated conclusion. Compact support, scalar duality, target-space generality, and L1 compactness are not involved.

## Mechanical evidence

`mfg.py coherence` produced no statement-specific warning and no zero-argument Prop warning for this declaration. Its failure was an out-of-date `docs/ledger.csv`; it also reported a still-claimed task for Periodic-Mass-Coordinates-Existence and an aggregate backlog of 379 upstream declarations without notes. No record was changed. The textual statement/challenge comparison is exact; no fresh compilation or kernel replay is claimed. No other system's comparison was read.


Form validation: `mfg.py audit-form` accepted this comparison with PASS; the required verdict line, binder table, classifications, ruling references, and relative-path form passed.
