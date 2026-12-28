# Fidelity audit (claude, claude-audit-2): Single-step

## Premises (from the source, before the Lean)

Gomes, Pimentel and Voskanyan 2016 (GPV), Section 4.4 (text read): Proposition 4.15 (p. 42) gives the one-step inequality d/dt of the integral of m^{beta_{n+1}} at most C [1 + ||b||^{2r}_{L^p} (integral of m^{beta_n})^theta], with beta_{n+1} = theta beta_n, theta greater than 1. Proposition 4.17 (pp. 43-44) integrates it in time and iterates by induction: with exponents r_n = r (theta^n - 1)/(theta - 1) it concludes integral of m^{beta_n} at most C + C ||b||^{2 r_n}_{L^r(0,T;L^p)}. Proposition 4.20 and Corollary 4.21 (pp. 44-46) do the same for p = infinity with a constant bound on the drift. So the book proves, by integrating the differential inequality and inducting on n, exactly the abstract time-integration and n-step iteration that the note states, but in terms of the PDE quantities (the integral of m^beta and the norms of b), not as free ODE statements. The note formalizes those two steps abstractly (y_k stands for the integral of m^{beta_k}, w for ||b||^{2r}_{L^p}, B^r for the L^infinity norm to the 2r), and its Fidelity says so ("formalizes the time-integration and iteration steps closing" the cited propositions).

## Proof sketch (own)

(1) y' at most C(1 + w y0^theta) at most C(1 + w M^theta) =: g, with g integrable because w is; a function y with a derivative everywhere on [0,T] and y' at most g integrable satisfies y(tau) - y(0) at most the integral of g (apply the Vitali-Caratheodory lower semicontinuous majorant h at least g with integral of (h - g) small: the lower Dini derivative of the integral of h minus y is at least h - y' at least 0 everywhere, hence it is nondecreasing; let the error tend to 0). With y0 in [0,M] and theta at least 0, y0^theta is at most M^theta. This gives the first bound, with no integrability assumed for y'. (2) Induction on n, with W the integral of w over [0,T] and e_n = (theta^n - 1)/(theta - 1), so e_0 = 0, e_{n+1} = 1 + theta e_n at least 1. n = 0: y_0 at most M_0 at most 2K for K at least M_0/2. Step: by the induction hypothesis y_n is nonnegative and at most K_n(1 + W^{e_n}) on [0,T] (so the majorant w y_n^theta is integrable, y_n being continuous), and (1 + x)^theta at most 2^{theta-1}(1 + x^theta); (1) with y_n in the role of y0 gives y_{n+1}(tau) at most M_{n+1} + C_n T + C_n K' W (1 + W^{theta e_n}), and W at most 1 + W^{e_{n+1}}, W^{1 + theta e_n} = W^{e_{n+1}}, so y_{n+1}(tau) at most K_{n+1}(1 + W^{e_{n+1}}), with K_{n+1} depending only on T, theta, M, C, n and not on y or w. (3) Take w constant equal to B^r: W = T B^r and (T B^r)^{e_n} = T^{e_n} B^{r e_n}. All three statements are true as stated, with K independent of y and w (or B), as the Lean quantifier order has K first.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| T real, 0 at most T (in the iterated parts) | typing | The horizon; for negative T the interval is empty and the first part is vacuous without the hypothesis |
| C, C_k nonnegative; theta nonnegative (first part) or theta greater than 1 (iterated) | source | The constants of Prop. 4.15 and the exponent theta greater than 1 of (4.21) |
| w integrable on [0,T], w nonnegative | source | w is the nonnegative time-dependent norm of the drift (L^r in time, hence integrable) |
| y0 in [0,M] on [0,T]; M_k, M_0 bounds | source | Bounds on the lower-level integral (e.g., (4.30)'s n = 0 step: the integral of m^{beta_0} is at most C) |
| y has derivative y' within [0,T] at every t in [0,T], y_k nonnegative for k less than n | source | The integrals of m^{beta_k} are nonnegative smooth functions of time; real powers need nonnegative bases (no junk) |
| y_{k+1}(0) at most M_{k+1} | source | Bound on the initial values of the iteration (induction base in Prop. 4.17 and Cor. 4.21) |
| y'_{k+1} at most C_k (1 + w y_k^theta) | source | The one-step inequality, Prop. 4.15 |
| B nonnegative, r positive, y'_{k+1} at most C_k + C_k B^r y_k^theta | source | The L^infinity drift case, Prop. 4.20 and Cor. 4.21 (with C_k the additive constant of (4.29)) |
| K nonnegative, depending only on T, theta, M, C, n, quantified before y, w, B | standing | Uniform constant as in Prop. 4.17 and Cor. 4.21 (the bound is for all drifts) |

## Verdicts

Conclusions: first part y(tau) at most y(0) + C tau + C M^theta times the integral of w over [0,tau]; iterated part y_n(tau) at most K(1 + W^{e_n}); constant-drift part y_n(tau) at most K(1 + B^{r e_n}). The exponents match r_n = r(theta^n-1)/(theta-1) of Prop. 4.17 (the book's norm to the power 2 r_n is the note's W^{e_n}); no integrability assumed for y' and no bare deriv (HasDerivWithinAt throughout); rpow bases nonnegative; the integral of w is of an integrable function so no junk. Vacuity: satisfiable (y = 0, w = 0). The Lean statements agree with the challenge file. No argument-free Prop, no definitions.

Verdict: PASS
