# Claude audit of Torus-Poincare-Sharp-L2

## Premises (source first)
Periodic Poincare on the unit torus with normalized Haar measure: for u in W^{1,2}(T^d) real, ||u - mean||_2 <= (2 pi)^{-1} (sum_j ||g_j||_2^2)^{1/2}. No direct printed source (Evans 5.8.1 and Brezis Ch 9 are contextual for the Euclidean case with an unspecified constant); derived from Parseval: removing the zero mode leaves frequencies with |k|^2 >= 1, and sum_j ||g_j||^2 = 4 pi^2 sum |k|^2 |u^(k)|^2.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N | source |  |
| u : W1p d 2 | source |  |

## Source against note / Lean
Conclusion: ||value u - const(mean of value u)||_{L^2} <= (2 pi)^{-1} sqrt(sum_i ||gradient i u||^2). Mean is a genuine integral since the value is in L^2 on a probability space (so integrable). Lp.const subtracts the constant class. Check by Parseval: ||u - u_bar||^2 = sum_{k != 0} |u^(k)|^2 <= sum_{k != 0} |k|^2 |u^(k)|^2 = (4 pi^2)^{-1} sum ||g_j||^2. So the inequality holds with constant 1/(2 pi), which is optimal (cos(2 pi x_1)). The note openly says optimality is not asserted. No division by zero: (2 pi)^{-1} > 0.

## Vacuity / junk
d = 0: the torus is a point, centered value zero, empty gradient sum: 0 <= 0. Fine. No junk integrals.

## Weak targets
Full inequality; the name "Sharp" is explained in the note.

Verdict: PASS
