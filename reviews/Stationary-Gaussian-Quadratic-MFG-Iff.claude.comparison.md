# Fidelity audit (claude): Stationary-Gaussian-Quadratic-MFG-Iff

## Premises from the source
Gomes, Pimentel and Voskanyan 2016, section 2.3 (eq. (2.8)), printed p. 16 (read from the text). In dimension d >= 1 the MFG on R^d is -Delta u + (1/2) abs(Du)^2 + beta abs(x)^2 = ln m + Hbar, -Delta m - div(m Du) = 0. One sets m = mu e^{-u}, so the second equation holds trivially, takes u = alpha abs(x)^2, which turns the first equation into 2 alpha^2 + alpha + beta = 0; if beta < 0 there is a solution alpha > 0; mu is fixed by the normalization of the integral of m, and Hbar by substituting into the first equation. So the source states the construction for nu = sigma = 1 and existence (for beta < 0); it does not print the converse (beta >= 0 gives no solution) nor the uniqueness of parameters.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d with 0 < d | source | "dimension d >= 1" |
| nu > 0 and sigma > 0 (viscosity and log-coupling coefficients) | ruled | section 14 generalization of the source's nu = sigma = 1; sketch: with u = alpha abs(x)^2, Delta u = 2 d alpha and abs(Du)^2 = 4 alpha^2 abs(x)^2, ln m = ln mu - (alpha/nu) abs(x)^2, and comparing coefficients of abs(x)^2 and the constant gives 2 alpha^2 + (sigma/nu) alpha + beta = 0 and Hbar = -2 nu d alpha - sigma ln mu; integrability and unit mass force alpha > 0 (for alpha <= 0, m >= mu > 0 is not integrable on R^d, d >= 1) and mu = (alpha/(pi nu))^{d/2}; the quadratic has a positive root iff beta < 0 (the roots sum to -sigma/nu < 0 and multiply to beta/2), namely the + root; so the general statement is true |
| beta real | source | the potential coefficient |
| ansatz u = alpha abs(x)^2 and m = mu exp(-(alpha/nu) abs(x)^2) with alpha, mu, Hbar real | source | the ansatz u = alpha abs(x)^2 and m = mu e^{-u/nu} (nu = 1 in the source) |
| m > 0 everywhere, m integrable with integral 1, HJ equation for all x | source | positive normalized density solving the first equation; the second (Fokker-Planck) equation is omitted because m = mu e^{-u/nu} satisfies -nu Delta m - div(m Du) = 0 identically (since nu Dm = -m Du), as the note says, so omitting it only strengthens necessity and uniqueness |

## Note against source
The note proves an iff (a solution of the ansatz exists iff beta < 0) and the formulas of the parameters; the source gives the construction for beta < 0. The note is therefore at least what the source states in the generalized (nu, sigma) setting, plus the converse and uniqueness (extra content proved, which the Fidelity section states plainly).

## Note against Lean
Lean: stationary_gaussian_quadratic_mfg_iff, with hypotheses 0 < d, nu > 0, sigma > 0, beta; u = fun x => alpha * norm x ^ 2, m = fun x => mu * exp(-(alpha/nu) * norm x ^ 2). The HJ equation is written with the trace of fderiv (gradient u) x (the Laplacian, genuine since u is smooth), 1/2 * norm(gradient u x)^2, beta * norm x ^ 2 = sigma * log (m x) + Hbar. Real.log is evaluated at m x which is positive by hypothesis (so no junk log), and log mu at mu > 0 (follows from m 0 = mu > 0). The conclusion of the second part: alpha = (-sigma + sqrt(sigma^2 - 8 nu^2 beta))/(4 nu), mu = (alpha/(pi nu))^(d/2) (rpow of a positive base, as alpha > 0), Hbar = -2 nu d alpha - sigma log mu; each matches my derivation above (roots of 2 alpha^2 + (sigma/nu) alpha + beta = 0 are (-sigma plus or minus sqrt(sigma^2 - 8 nu^2 beta))/(4 nu)). Vacuity: for d = 0 the statement would be false (note says hd is needed); with 0 < d the hypotheses are satisfiable when beta < 0 (alpha > 0 root, mu normalizing). For beta >= 0, the left side is empty, consistent with the iff.

Verdict: PASS
