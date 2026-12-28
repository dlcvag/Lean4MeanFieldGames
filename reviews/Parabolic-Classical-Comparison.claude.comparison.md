# Fidelity audit (claude): Parabolic-Classical-Comparison

## Premises
Source named: Evans 2010, section 7.1.4, Theorem 9 (pp. 390-391), with a cross-reference to Theorem 11. Evans does not print the comparison statement itself; it is an immediate corollary of Theorem 9 (weak maximum principle for c >= 0) applied to w = u - v, and the note says so ("immediate comparison corollary"). Setting as in Evans (see the companion audit of the weak maximum principle): U bounded open, U_T = U x (0,T], Gamma_T the parabolic boundary, continuous symmetric uniformly parabolic coefficients, c >= 0, u and v in C^2_1(U_T) intersect C(closure U_T).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| n with 0 < n, U open bounded nonempty, T > 0 | source | Evans' standing setting on U and T; positivity of n and nonemptiness of U are needed only for the parabolic boundary to be nonempty (typing in spirit) |
| a b c continuous on U_T, hsymm, theta > 0 with hpar, c >= 0 | source | the same standing assumptions and hypothesis c >= 0 as Theorem 9 |
| u and v each C^2 in x, C^1 in t, with jointly continuous D_x, D_x^2, u_t on U_T, continuous on closure U_T | source | u, v in C^2_1(U_T) intersect C(closure U_T), the class of Theorem 9 |
| hpde: u_t + L u <= v_t + L v on U_T | source | the comparison hypothesis (u subsolution relative to v) |
| hbd: u <= v on Gamma_T (closure U x {0} union frontier U x [0,T]) | source | u <= v on the parabolic boundary |
| conclusion u <= v on closure(U x (0,T]) | source | the comparison conclusion |

## Proof sketch (corollary with no verbatim printed statement)
Let w = u - v. By linearity of fderiv, derivWithin and finite sums, w has the same C^2_1 regularity and continuity on closure U_T, and (w_t + L w) = (u_t + L u) - (v_t + L v) <= 0 on U_T. Theorem 9(i) gives max over closure U_T of w <= max over Gamma_T of w^+; on Gamma_T we have w <= 0, so w^+ = 0 there, hence w <= 0 everywhere on closure U_T, i.e. u <= v. Each step is valid with the stated hypotheses; the sign of c is used only through the weak maximum principle. So the statement is true and is the standard comparison principle.

## Note against Lean
The Lean signature carries the same hypotheses for u and for v (regularity, joint continuity of derivatives) and the single inequality hpde in the explicit form with fderiv and derivWithin. Both sides' derivative values are genuine on U_T because of the C^2 and C^1 hypotheses, so no junk-valued derivative enters. The conclusion is for every p in closure U_T. No constants. The statement is not weak: it is the comparison principle with c >= 0 and variable coefficients, in the general bounded domain.

## Remark
The Fidelity section says plainly it formalizes the immediate comparison corollary of Theorem 9, so it does not claim a printed statement. (It does not carry the project-lemma tag; I flag that in my report.)

Verdict: PASS
