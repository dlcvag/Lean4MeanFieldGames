# Fidelity audit (claude, claude-audit-2): Parabolic-Weak-Maximum-Principle

## Premises (from the source, before the Lean)

Evans, PDE, 2nd ed., Section 7.1.4a, Theorem 8 (printed pp. 389-390, pages read as images; PDF pages 403-404). Setting (Section 7.1.1 and eq. (61)): U bounded open in R^n, U_T = U x (0,T], Gamma_T = closure of U_T minus U_T (parabolic boundary); L u = minus the sum of a^{ij} u_{x_i x_j} plus the sum of b^i u_{x_i} plus c u, coefficients continuous, a^{ij} = a^{ji}, uniformly parabolic: theta |xi|^2 at most the sum of a^{ij} xi_i xi_j for some theta greater than 0. Theorem 8: u in C^2_1(U_T) intersect C(closure of U_T) and c = 0 in U_T. (i) If u_t + Lu is at most 0 in U_T (subsolution) then max over the closure of U_T equals max over Gamma_T. (ii) If u_t + Lu is at least 0 then min over the closure equals min over Gamma_T. C^2_1 means u, D_x u, D_x^2 u, u_t are continuous in U_T, with u_t at points of the top t = T understood one-sidedly. Proof: perturb u^eps = u - eps t, an interior or top maximum has u_t at least 0, D_x u = 0, D_x^2 u at most 0, hence u^eps_t + L u^eps at least 0, contradicting the strict inequality; let eps tend to 0.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| n natural number, 0 less than n | source | U in R^n, n at least 1 |
| U open, bounded, nonempty | source | Bounded open set U (nonemptiness is implicit: otherwise the maximum over the empty set is meaningless; it is what makes the stated sup and inf genuine) |
| T real, 0 less than T | source | Final time T greater than 0 |
| a, b with continuity on U x (0,T] | source | Continuous coefficients, eq. (61) |
| hsymm: a^{ij} = a^{ji} | source | a^{ij} = a^{ji} assumed on p. 389 |
| theta greater than 0 and the uniform parabolicity inequality on U x (0,T] | source | Uniform parabolicity of Section 7.1.1 |
| u regularity: slicewise C^2 on U, slicewise C^1 in t on (0,T], joint continuity of D_x u, D_x^2 u, u_t on U x (0,T], continuity on the closure of U x (0,T] | source | The class C^2_1(U_T) intersect C(closure U_T), spelled out (one-sided time derivative at t = T via derivWithin on (0,T]) |
| c is absent | source | The hypothesis c = 0 of (62) |
| the subsolution (resp. supersolution) inequality on U x (0,T] | source | (63) and (64) |

## Theorem verdicts

- Conclusion (i): there exists q in Gamma_T = (closure U x {0}) union (frontier U x [0,T]) with u p at most u q for all p in the closure of U x (0,T], and the sup of u over the closure equals the sup over Gamma_T. Since u is continuous and both sets are compact and nonempty, the sup/inf are genuine max/min and this is exactly "max over closure of U_T equals max over Gamma_T" (the existence of q is the same statement). Gamma_T agrees with Evans's: closure of U x (0,T] is closure U x [0,T], minus U x (0,T] gives closure U x {0} union frontier U x [0,T]. (ii) symmetric.
- Constants and witnesses: none.
- Extra: nothing added beyond the source; hypotheses not needed by the proof (hn, continuity of coefficients) are kept as in Evans, as the note says.

## Vacuity and junk values

Satisfiable (n = 1, U = (0,1), a = 1, b = 0, u = 0). fderiv: U is open and u slicewise C^2, so fderiv and the iterated fderiv are genuine derivatives at every x in U for each t in (0,T]; derivWithin on (0,T] has unique differentiability (left derivative at T, two-sided inside), so it is the genuine time derivative and does not default to 0. sSup/sInf are over nonempty compact subsets of R (genuine max/min). The quadratic form symmetric-positive-semidefinite pairing with D_x^2 u is the standard one. No definitions and no argument-free Prop.

Verdict: PASS
