# Claude audit of Strongly-Monotone-Inverse-Lipschitz

## Premises (source first)
Zarantonello / Brezis Thm 5.6 contraction argument, adapted to a nonlinear map: H real Hilbert, A : H -> H with c ||u-v||^2 <= <Au-Av,u-v> (strong monotonicity, c>0) and ||Au-Av|| <= L||u-v|| (global Lipschitz). Then A is a bijection and its inverse is Lipschitz with constant 1/c. The note records that there is no numbered verbatim source: Brezis Thm 5.6 (linear/coercive, with projection) and Evans 9.1 give the argument; it is a standard result.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| H NormedAddCommGroup, InnerProductSpace R H, CompleteSpace H | source | real Hilbert |
| A : H -> H (no linearity) | source |  |
| c L : NNReal, hc : 0 < c | source |  |
| hstrong : forall u v, c //u-v//^2 <= inner (Au-Av) (u-v) | source | strong monotonicity |
| hlip : LipschitzWith L A | source | continuity of the form generalizes to a global Lipschitz bound |

## Truth check
Strong monotonicity and Cauchy-Schwarz give c||u-v|| <= ||Au-Av||, so A is injective with Lipschitz inverse of constant 1/c on its range. Surjectivity: for f, T(u) = u - rho(Au - f) with rho = c/(L^2+c^2) is a contraction with factor sqrt(1 - c^2/(L^2+c^2)) < 1 (expand ||T u - T v||^2 = ||u-v||^2 - 2 rho <Au-Av,u-v> + rho^2 ||Au-Av||^2 <= (1 - 2 rho c + rho^2 L^2)||u-v||^2 = (1 - c^2/(L^2+c^2))||u-v||^2); Banach's fixed point theorem in the complete H gives a solution of Au = f. So the conclusion holds.

## Source against note / Lean
Conclusion: Bijective A and exists B with LeftInverse, RightInverse and LipschitzWith c^{-1}: all three parts. c^{-1} in NNReal is an ordinary inverse since c > 0, no division-by-zero junk. L = 0 is allowed (then c = 0 by monotonicity and hc fails, so effectively L >= c; the case is consistent, not vacuous).

## Vacuity
Satisfiable (A = identity, c = L = 1; or A = c.id).

## Weak targets
Full theorem, not a lemma.

Verdict: PASS
