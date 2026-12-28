# Fidelity comparison: Kuhn-Tucker-Convex-Constraints

Auditor: codex. Date: 2026-11-23. Independent statement audit.

## Source premises recorded before opening the formal targets

Source: bibliography key `Ekeland`, Ekeland and Temam, *Convex Analysis and Variational Problems* (1999), Chapter III, section 5, printed pp. 67-69 (PDF pp. 82-84), especially Theorem 5.2, equations (5.33)-(5.37), and the sign-convention footnote on p. 68. I inspected the scanned pages directly. The book takes V=R^n and Y=R^m, a closed convex admissible set A in V, an l.s.c. convex real-valued objective J on A, and m real-valued convex l.s.c. constraints B_i on A. The feasible set is {u in A : every B_i(u)<=0}. Slater qualification means there exists one u0 in A with every B_i(u0)<0. The preceding Theorem 5.1 assumes a finite primal infimum. For any candidate ubar in A, Theorem 5.2 characterizes its being a primal minimizer by existence of a multiplier pbar<=0 making (ubar,pbar) a saddle point of L(u,p)=J(u)-sum_i p_i B_i(u). The universal tests range over all u in A and admissible multiplier vectors. Complementary slackness gives each pbar_i B_i(ubar)=0. The p. 68 footnote explicitly recommends changing p to -p to obtain the usual nonnegative multipliers and the plus-sign Lagrangian. The displayed p>=0 in (5.36) conflicts with (5.35) and (5.30); I use the consistent admissible sign and the explicit footnote, rather than importing that typographical error. No differentiability is assumed and no minimizer is asserted to exist without an attainment premise. The multiplier may depend on the entire program and the candidate minimizer.

## Source against note and independent generalization check

The Statement and the actual theorem/challenge agree. The real normed domain is more general than the printed R^n; closedness of A and lower semicontinuity of J and the B_i are also dropped. These are legitimate generalizations under plan.md section 14 (functional analysis in the setting the argument requires), not extra hypotheses. The Fidelity section discloses the domain change and multiplier convention but would be clearer if it also named the dropped closedness and lower-semicontinuity assumptions. No finite-value hypothesis is missing: if the forward side holds, its minimum is the finite real number J(ubar); the backward side proves attainment directly. The result characterizes minimizers, not their existence. Values outside A have no effect.

Here is my independent proof of the stronger formulation, including the discarded topological assumptions. Assuming ubar minimizes the program, consider the open convex upward set U in R^(1+m) consisting of (r,s) for which some u in A satisfies J(u)-J(ubar)<r and B_i(u)<s_i for every i. Convexity follows from convexity of J and B_i and of A; U is open by its strict inequalities. The origin is not in U, since otherwise there would be a feasible point with smaller objective. Finite-dimensional separation gives a nonzero coefficient vector (alpha,lambda) with alpha*r+sum lambda_i*s_i>=0 throughout U. Upward closure forces alpha and every lambda_i to be nonnegative. If alpha=0, Slater's strictly negative constraint vector and the nonzero lambda contradict this inequality; for m=0, alpha=0 already contradicts nonzeroness. Normalize alpha=1. Taking decreasing limits of r and s gives J(u)-J(ubar)+sum lambda_i*B_i(u)>=0 for every u in A. At ubar, feasibility makes every summand nonpositive; the inequality forces their sum and then each summand to be zero. This gives the stated multipliers. Conversely, primal feasibility, nonnegative multipliers and slackness yield J(ubar)=L(ubar,lambda)<=L(u,lambda)<=J(u) for any feasible u. Neither a norm on V, completeness, closedness nor lower semicontinuity was used. This verifies the generalization rather than relying on the compiled proof.

## Binder and hypothesis table

The first fourteen rows cover every outer binder; subsequent rows expose quantified witnesses, tests and component hypotheses inside the statement. No project-defined bundle or predicate occurs in the target's type. `Convex` and `ConvexOn` are Mathlib's usual convexity predicates.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe parameter of V | typing | Type universe only. |
| V : Type | ruled | plan.md section 14 permits the general normed domain; independent separation proof above. |
| NormedAddCommGroup V | ruled | plan.md section 14; ordinary normed-space structure, stronger than this algebraic proof needs. |
| NormedSpace R V | ruled | plan.md section 14; real vector-space operations used by convexity. |
| m : Nat | source | Number of finite scalar constraints; m=0 is the empty finite family and reduces to unconstrained minimization. |
| A : Set V | source | Admissible set. |
| hA_conv : Convex R A | source | Convexity of A. |
| J : V -> R | source | Objective, restricted to A as in the source. |
| hJ_conv : ConvexOn R A J | source | Convexity of J on A. |
| B : Fin m -> V -> R | source | Finite family of real constraint functions; values off A irrelevant. |
| hB_conv : forall i, ConvexOn R A (B i) | source | Each constraint is convex on A. |
| hslater : exists u0 in A, forall i, B i u0 < 0 | source | Qualification (5.34). |
| u_bar : V | source | Arbitrary candidate minimizer. |
| hu_bar : u_bar in A | source | Candidate lies in the admissible set. |
| i : Fin m in hB_conv | source | All constraint indices. |
| u0 in hslater | source | One strictly feasible witness for the entire family. |
| u0 in A in hslater | source | Slater point must be admissible. |
| i : Fin m in hslater | source | Strictness applies to every constraint simultaneously. |
| B i u0 < 0 in hslater | source | Strict feasibility, not weak feasibility. |
| i : Fin m on the primal-feasibility side | source | All constraints at ubar. |
| B i u_bar <= 0 on the left | source | Primal feasibility. |
| u : V on the minimum side | source | Arbitrary competing point. |
| u in A on the minimum side | source | Comparison restricted to A. |
| i : Fin m in competitor feasibility | source | All constraints on each competitor. |
| forall i, B i u <= 0 in competitor feasibility | source | Only feasible points are compared on the left. |
| lam : Fin m -> R | source | Existential multiplier vector, lambda=-p from the source's footnote. |
| i : Fin m in multiplier nonnegativity | source | Every multiplier coordinate. |
| 0 <= lam i | source | Dual feasibility after the sign change. |
| i : Fin m in right-hand primal feasibility | source | All primal constraints remain explicit. |
| B i u_bar <= 0 on the right | source | Required by the full saddle-point characterization. |
| i : Fin m in complementary slackness | source | Each coordinate, not just a summed identity. |
| lam i * B i u_bar = 0 | source | Equation (5.37) after the sign change. |
| u : V in Lagrangian comparison | source | All admissible competitors, including primal-infeasible ones. |
| u in A in Lagrangian comparison | source | Lagrangian is minimized on A. |
| i : Fin m in each finite sum | source | The finite pairing in (5.35). |

## Definitions, quantifiers, witnesses and boundary checks

`ConvexOn` includes convexity of A and the ordinary Jensen inequality; this duplication is harmless and does not hide a closedness, differentiability or existence assumption. There is no project structure with unlisted fields. The production declaration in `lean/AnalysisBase/Convex/ConeConstraints.lean:716` and challenge declaration in `Challenges/AnalysisBase/Convex/ConeConstraints.lean` have the same binders and conclusion. The multiplier is chosen after J, B, A and ubar, and before the universally quantified competitor u. It may depend on the whole program and ubar, exactly as in the source; it cannot change with the competitor or coordinate being tested. It need not be unique. No constants or bounds are asserted.

Nonvacuity: take V=R, A=R, m=1, J(x)=x^2 and B_0(x)=-1. Slater holds at 0, ubar=0 minimizes, and lambda_0=0 witnesses the right side. An active-constraint example is J(x)=x, B_0(x)=-x, A=R, ubar=0, with Slater point 1 and multiplier 1. With m=0 the empty sum is 0, Slater reduces to A being nonempty (already witnessed by ubar), and both sides are the same unconstrained minimum assertion. Empty A has no candidate hu_bar and is not illicitly used to establish existence.

No integral, derivative, extended-real conversion, quotient representative or arbitrary-choice value occurs in the target. The explicit right-side primal feasibility prevents the false weakened statement: J(x)=x^2, B(x)=1-x and ubar=0 would otherwise admit lambda=0 although ubar is infeasible (Slater holds at 2). This trap is correctly avoided. The source's saddle relation is fully captured by feasibility, slackness and Lagrangian minimization; this is not merely a necessary condition or a differentiable special case. Every hypothesis has standard mathematical meaning. The phrase “first-order” in Why it matters is informal; the actual Statement correctly uses global Lagrangian minimization and assumes no derivatives.

## Mechanical warnings and scope of validation

`python3 tools/mfg.py coherence` produced no warning for this declaration and no nullary-Prop warning. Its exit status was 1 only because the generated book edition is stale; unrelated open-task warnings and the general upstream-note count do not concern this target. I did not change the book, run a build, record an audit, or read another comparison. The source pages, full target signature, relevant definition meanings, and challenge were inspected directly.

Verdict: PASS
The note and independent challenge state the full minimizer/multiplier equivalence with the correct sign and explicit primal feasibility. The generalization beyond the source's finite-dimensional closed/l.s.c. formulation is valid by the separation argument above under plan.md section 14.
