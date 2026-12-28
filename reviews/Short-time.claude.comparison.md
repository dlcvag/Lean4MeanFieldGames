# Fidelity audit (claude): Short-time

## Premises
Source named: Gomes, Pimentel and Voskanyan 2016, Proposition 9.11 (p. 87) and Theorem 9.12 with equations (9.8)-(9.9) (printed pp. 88-89). What is printed (p. 88-89, inside the proof of Theorem 9.12): from the integral inequality (9.8) h(t) <= C + C int_0^t h^beta, with H(t) = int_0^t h^beta, H' = h^beta <= C(1+H)^beta (9.9); integrating with H(0) = 0 gives (1+H)^{1-beta} >= 1 - (beta-1)C t, so H(t) <= (1 - (beta-1)C t)^{-1/(beta-1)} for t < t1 = 1/((beta-1)C), and h(t) <= C + C H(t) <= C + C (t1 - t)^{-1/(beta-1)}. So the printed material is an inline argument for the integral inequality (the first and the third statements are its abstract forms). The second statement (y' <= C y^a + C) does not appear in the cited pages. The note is therefore a set of standard Bernoulli/Bihari ODE lemmas extracted from and generalizing the printed steps; the Fidelity section says it formalizes the bounds "closing" those results and that the first inequality generalizes (9.9) from H(0) = 0 to arbitrary H(0) >= 0. I judged these as stepping-stone project lemmas compared against standard mathematics, with my own proofs below.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| T >= 0, C > 0 | standing | time horizon and the constant of the differential inequality, as in the printed argument (C > 0 is needed for the scale t1) |
| beta > 1 (first and third), a > 1 (second) | standing | superlinearity exponent of the Bernoulli/Bihari inequality |
| H nonneg on [0,T] with HasDerivWithinAt H (H' t) (Icc 0 T) t and H' t <= C (1+H t)^beta | standing | the differential inequality (9.9) in a within-interval form so no junk from deriv |
| y nonneg with y' <= C y^a + C | standing | the Bihari-type inequality of the second item |
| h continuous and nonneg on [0,T] with h(t) <= C + C integral over [0,t] of h^beta | source | the integral inequality (9.8) |
| t < t1 and t in [0,T] | standing | the bound is for t below the blow-up time, restricted also to the interval where hypotheses hold |

## Proofs (own)
(1) Put G = (1+H)^{1-beta} (positive, differentiable within [0,T]). G' = (1-beta)(1+H)^{-beta} H' >= -(beta-1)C since H' <= C(1+H)^beta and 1 - beta < 0. By the mean value inequality G(t) >= G(0) - (beta-1)C t = (beta-1)C (t1 - t) with t1 = G(0)/((beta-1)C) = (1+H(0))^{1-beta}/((beta-1)C) > 0. For t < t1 the right side is positive, and 1 + H(t) = G(t)^{-1/(beta-1)} <= ((beta-1)C (t1 - t))^{-1/(beta-1)}, which is the stated bound. (2) 1 + y^a <= (1+y)^a for y >= 0, a >= 1, hence y' <= C(1+y)^a; apply (1) with beta = a to y: 1 + y(t) <= ((a-1)C(t1-t))^{-1/(a-1)} with t1 = (1+y(0))^{1-a}/((a-1)C); subtract 1. (3) With H(t) = int_0^t h^beta (h continuous so H is C^1 with H' = h^beta, H(0) = 0), h <= C(1+H) gives H' <= C^beta (1+H)^beta; apply (1) with constant C^beta: t1 = 1/((beta-1)C^beta) and 1 + H(t) <= ((beta-1)C^beta(t1-t))^{-1/(beta-1)}. Then h(t) <= C(1+H(t)) <= C ((beta-1)C^beta (t1-t))^{-1/(beta-1)} = ((beta-1)C(t1-t))^{-1/(beta-1)}, since C * C^{-beta/(beta-1)} = C^{-1/(beta-1)}. This is exactly the Lean statement. All three statements are true.

## Note against Lean
The three Lean theorems (le_of_hasDerivWithinAt_one_add_rpow_short_time, le_of_hasDerivWithinAt_rpow_le_short_time, le_of_integral_rpow_le_short_time) have exactly the stated hypotheses and the conclusions with t1 = (1 + H 0)^(1-beta)/((beta-1)C), (1+y 0)^(1-a)/((a-1)C) and 1/((beta-1) C^beta), the conclusion 0 < t1 and the bound for all t in Icc 0 T with t < t1. Real powers are rpow of nonnegative bases (1 + H t and y t are nonnegative) with positive exponents or reciprocals of positive quantities, so no junk of rpow at a negative base or division by zero occurs (t1 - t > 0, (beta-1)C > 0). The integral is interval integral of the continuous function h^beta on [0,t] subset [0,T] (genuine). Constants depend only on beta, C and H(0), as the source (t1 is explicit).

## Weak target
None: the full bounds, not only a qualitative blow-up. The challenge DifferentialInequalities covers the same signature.

Verdict: PASS
