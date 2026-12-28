# Fidelity audit (claude): Parabolic-Weak-Maximum-Principle-Nonnegative-Zeroth-Order

## Premises from the source
Evans 2010, section 7.1.4, Theorem 9 (pp. 390-391). Standing: U subset R^n bounded open, U_T = U x (0,T], Gamma_T = closure(U_T) minus U_T the parabolic boundary; L u = minus sum a^{ij} u_{x_i x_j} + sum b^i u_{x_i} + c u in nondivergence form with continuous coefficients a^{ij}, b^i, c, a^{ij} = a^{ji}, and the uniform parabolicity condition (theta |xi|^2 <= sum a^{ij} xi_i xi_j, theta > 0) of section 7.1.1. Theorem 9: assume u in C^2_1(U_T) intersect C(closure U_T) and c >= 0 in U_T. (i) If u_t + L u <= 0 in U_T then max over closure U_T of u <= max over Gamma_T of u^+. (ii) If u_t + L u >= 0 then min over closure U_T of u >= minus max over Gamma_T of u^-. C^2_1(U_T) means u, D_x u, D_x^2 u, u_t are continuous in U_T.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| n with 0 < n | typing | for n = 0 the open set U would be the whole point and its frontier empty; n >= 1 is the source's setting (R^n with n >= 1) and makes the parabolic boundary nonempty |
| U open (hU) | source | U open |
| U bounded (hUb) | source | U bounded open set |
| U nonempty (hUne) | typing | needed so that the max over a nonempty compact set makes sense; the empty U is the vacuous case |
| T > 0 | source | time horizon |
| a b c coefficient functions on R^n x R, continuous on U x (0,T] | source | "coefficients continuous" |
| theta > 0 and hpar uniform parabolicity on U_T | standing | section 7.1.1 uniform parabolicity |
| hsymm a^{ij} = a^{ji} on U_T | standing | symmetry assumed in section 7.1.4 |
| hc_nonneg c >= 0 on U_T | source | hypothesis of Theorem 9 |
| hux u(.,t) is C^2 on U for t in (0,T] | source | part of C^2_1 |
| hut u(x,.) is C^1 on (0,T] for x in U | source | part of C^2_1, derivative at T one-sided |
| hux_cont, huxx_cont, hut_cont joint continuity of D_x u, D_x^2 u, u_t on U_T | source | the continuity in the definition of C^2_1 (joint, not only separate) |
| huc u continuous on closure(U x (0,T]) | source | u in C(closure U_T) |
| subsolution or supersolution inequality on U_T (in both parts) | source | (i) and (ii) |

## Note against source
Conclusion (1) of the note: exists q in Gamma_T with u(p) <= max(u(q),0) for all p, and sup over closure U_T of u <= sup over Gamma_T of max(u,0). Evans: max u <= max u^+ over Gamma_T. Since u is continuous on the compact closure U_T (U bounded, so closure(U x (0,T]) = closure U x [0,T] is compact) and Gamma_T is a nonempty compact set (U nonempty bounded in R^n with n >= 1 has nonempty frontier because R^n is connected), the sSup are true maxima of bounded sets, and q can be taken as a maximizer of u on Gamma_T; then max u^+ over Gamma_T = max(u(q),0). So the Lean conclusion is equivalent to Evans (i) (and the existence statement is the same fact). Part (2) is dual and equivalent in the same way (-max(-u(q),0) <= u(p) with q a minimizer of u on Gamma_T; -sSup of max(-u) <= sInf u). The note records its differences from the printed statement (explicit C^2_1, 0 < n, U nonempty, q witness). Nothing is restricted: it covers both (i) and (ii).

## Note against Lean
Gamma_T in Lean is closure U x {0} union frontier U x [0,T], which equals closure(U_T) minus U_T (closure(U_T) = closure U x [0,T]). Spatial derivatives are fderiv of the slice function applied to the unit vectors (genuine since slices are C^2 on the open U), mixed second derivatives are fderiv (fderiv slice), time derivative is derivWithin on Ioc 0 T (genuine, since Ioc 0 T has unique differentiability, including at T). The operator is u_t - sum a u_xx + sum b u_x + c u as in the source (the minus sign from L). The existence of derivatives is guaranteed by the C^2 and C^1 hypotheses, so no fderiv-junk case arises on U_T. sSup and sInf are on bounded nonempty sets as argued. Constants: none; the statement is qualitative. Vacuity: satisfiable (u identically 0 etc.), and nonvacuous since the hypotheses are the source's.

## Weak targets
Not weak: the full Theorem 9 (both parts) is stated, not only the c = 0 case.

Verdict: PASS
