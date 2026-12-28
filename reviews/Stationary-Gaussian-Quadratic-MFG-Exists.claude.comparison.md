# Fidelity audit (claude, claude-audit-2): Stationary-Gaussian-Quadratic-MFG-Exists

## Premises (from the source, before the Lean)

Gomes, Pimentel and Voskanyan 2016, Section 2.3 (printed p. 16, text read): in dimension d at least 1, the MFG in R^d (2.8): -Delta u + |Du|^2/2 + beta |x|^2 = ln m + H, -Delta m - div(m Du) = 0. Set m = mu e^{-u} so the second equation holds, take u = alpha |x|^2; the first equation then gives 2 alpha^2 + alpha + beta = 0, which has a root alpha greater than 0 if beta is less than 0; mu is fixed by the normalization integral of m = 1, and H by substituting in the first equation. The source has viscosity 1 and coupling coefficient 1, and the printed normalization is over R (a misprint for R^d); the source states only the ansatz and the Riccati equation, not the final formulas.

## Own verification of the generalization and the formulas

With nu and sigma positive: u = alpha |x|^2 gives Du = 2 alpha x, Delta u = 2 alpha d, |Du|^2/2 = 2 alpha^2 |x|^2; m = mu exp(-(alpha/nu)|x|^2) gives ln m = ln mu - (alpha/nu)|x|^2. The Hamilton-Jacobi equation reads -2 nu alpha d + (2 alpha^2 + beta)|x|^2 = sigma ln mu + H - sigma (alpha/nu)|x|^2, i.e. the |x|^2 coefficients match iff 2 alpha^2 + (sigma/nu) alpha + beta = 0, whose positive root for beta less than 0 is alpha = (-sigma + sqrt(sigma^2 - 8 nu^2 beta))/(4 nu) (the discriminant exceeds sigma^2), and the constants match iff H = -2 nu alpha d - sigma ln mu. Fokker-Planck: Dm = -(2 alpha/nu) x m, so nu Delta m + div(m Du) = div(nu Dm + 2 alpha x m) = div(0) = 0. Normalization: the integral of exp(-(alpha/nu)|x|^2) over R^d is (pi nu / alpha)^{d/2}, so mu = (alpha/(pi nu))^{d/2}. All formulas and equations of the note are correct, and for nu = sigma = 1 they reduce to the source's ansatz and Riccati equation.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| d natural number, 0 less than d | source | Dimension d at least 1 |
| nu real, 0 less than nu | ruled | Source has viscosity 1; a positive viscosity is a harmless generalization of a parameter (section 14); the computation above covers it |
| sigma real, 0 less than sigma | ruled | Source has coupling coefficient 1; section 14, same computation |
| beta real, beta less than 0 | source | "If beta is less than 0 the equation has a solution alpha greater than 0" |
| alpha, mu, Hbar as the displayed explicit formulas | source | The ansatz u = alpha times the squared norm of x, m = mu e^{-...}, mu by normalization and H by substitution, with the formulas computed above |
| conclusions: alpha positive, Riccati equation, smoothness and positivity of u, m, integrability and unit mass of m, the two equations pointwise for every x | source | The content of the Section 2.3 construction (the source does not print these formulas; they are the completion of its ansatz, verified above) |

## Theorem verdicts and junk values

The Hamilton-Jacobi equation is stated with the Laplacian as the trace of the derivative of the gradient (trace of the Jacobian of the gradient vector field), and the divergence of m Du as the trace of the derivative of the vector field m Du; for C-infinity u, m these are the classical Laplacian and divergence at every point (no fderiv junk). m is positive so ln m is genuine; the integral of m is of an integrable function (integrability is part of the conclusion). Constants: all explicit. Vacuity: nothing unsatisfiable; the hypotheses nu, sigma positive, beta negative are satisfiable. The Lean statement matches the challenge. The source's printed normalization over R instead of R^d is a harmless misprint and the note correctly integrates over R^d (the misprint list is outside this audit).

Verdict: PASS
