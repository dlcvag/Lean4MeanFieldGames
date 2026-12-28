# Fidelity audit (claude, claude-audit-2): Relative-Isoperimetric-Inequality

## Premises (from the source, before the Lean)

Evans and Gariepy 2015, Theorem 5.11 (Isoperimetric inequalities), printed pp. 217-218 (text read): E a bounded set of finite perimeter in R^n (n at least 2, as 1* = n/(n-1) is used); (ii) for each ball B(x,r), min{L^n(B(x,r) cap E), L^n(B(x,r) minus E)}^{1-1/n} is at most 2 C_2 ||partial E||(B^0(x,r)), where C_2 is the constant of Theorem 5.10(ii), the Poincare inequality ||f - (f)_{x,r}||_{L^{1*}(B(x,r))} at most C_2 ||Df||(B^0(x,r)) for balls and f in BV_loc, and B(x,r) is the closed ball, B^0 its interior. The proof applies 5.10(ii) to f = the characteristic function of B cap E, splits on whether the average is at most 1/2, and loses the factor 2. The constant depends only on n (translation and scaling invariance). The perimeter measure ||partial E||(U) is the variation sup of the integral of chi_E div phi over C^1_c(U; R^n) fields with |phi| at most 1.

## Source against note

The note drops the global hypotheses "bounded" and "finite perimeter" and keeps only the local one carried by the right side. This is a strengthening, true as stated: if V_B(1_S) is infinite the right side is plus infinity (2 C_2 positive), so the inequality holds trivially in the extended reals; if V_B(1_S) is finite then 1_S is in BV(B) on the open ball, f = 1_{S cap B} is in BV_loc(R^n) (a Lipschitz domain, bounded function with a trace, so S cap B has finite perimeter in R^n), its variation in the open ball B^0 is V_B(1_S), and the book's proof applies verbatim. The open ball is used on both sides, which does not change Lebesgue measure (the sphere is null). The constant is existentially quantified before x, r, S, so it depends only on d, matching C_2.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| d natural number, 2 at most d | source | n at least 2 so that 1* is defined (Section 4.5) |
| C_2 positive real, chosen before x, r, S | source | The constant C_2 of Theorem 5.10(ii), depending only on n |
| x in R^d, r positive | source | Every ball B(x,r) |
| S Borel measurable | source | E is a measurable set (a set of finite perimeter) |
| (no bounded or finite-perimeter hypothesis on S) | standing | Dropped hypotheses; the conclusion is trivial when V is infinite and follows from the same proof when V is finite; see above |

## Definitions and junk values

variation Omega u is the supremum over C^1 compactly supported fields in Omega with norm at most 1 of ofReal of the integral of u div phi over Omega, an ENNReal (the sup is nonnegative because phi and -phi are both admissible), exactly the book's variation. For u = 1_S bounded with phi compactly supported the integrand is integrable, so there is no integral junk. The ENNReal power with exponent 1 - 1/d in (0,1) of a min of finite ball volumes is finite and genuine; the statement is read in [0, infinity] with ofReal (2 C_2) times infinity equal to infinity (positive constant, so no 0 times infinity). Vacuity: hypotheses are satisfiable; the statement is not a weak target (it is the full relative inequality, stronger than the book's). The Lean statement is the challenge statement.

Verdict: PASS
