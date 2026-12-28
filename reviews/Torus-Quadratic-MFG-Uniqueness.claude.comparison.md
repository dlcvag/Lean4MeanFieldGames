# Fidelity audit (claude): Torus-Quadratic-MFG-Uniqueness

## Premises from the source
Gomes, Pimentel and Voskanyan 2016, section 1.1.5, Theorem 1.3 (printed p. 13; read from the text): assume the coupling F satisfies the Lasry-Lions monotonicity condition (1.22), integral of (F(x,m1) - F(x,m2))(m1 - m2) > 0 for m1 not equal m2 (probability densities); then there is at most one classical solution (u, m) of (1.1)-(1.2) (stationary MFG on T^d with m >= 0, integral m = 1, u normalized by zero mean for uniqueness of u). The proof subtracts the HJ equations, multiplies by m1 - m2, subtracts the Fokker-Planck equations multiplied by u1 - u2, integrates by parts, and gets the integral of F-difference times m-difference plus the integral of (m1 + m2)/2 abs(Du1 - Du2)^2 <= 0. Section 6.1 eq. (6.1) is the same system with viscosity epsilon >= 0 in general form. The source states it for general Hamiltonians; the quadratic Hamiltonian system is its model case.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d with d >= 0, nu >= 0 (hnu not used by the proof), P in R^d, V : R^d -> R with no regularity | ruled | restricted statement, a stepping stone: decided by the owner on 22 November 2026 (restricted statements ruling, plan.md section 7 Review rules). The title names the quadratic restriction ("quadratic MFGs"); the Statement is the Hamiltonian (1/2) abs(P + p)^2 + V(x) and viscosity nu; the Fidelity section says the source states general Hamiltonians and that this proves less; it does not count as the source's Theorem 1.3 |
| F : (R^d -> R) -> R^d -> R, nonlocal coupling with no regularity | source | the coupling F[m] of the source (nonlocal case F : P(R^d) -> C^infinity, applied here to functions) |
| u1 u2 m1 m2 C^infinity and Z^d-periodic, m1 m2 > 0 | source | classical solutions are C^infinity with m > 0 (source section 6, "classical solution") on T^d |
| integral of m_i over the cell = 1 | source | probability densities |
| integral of u_i over the cell = 0 | source | zero-mean normalization of u, as in (2.2) |
| two HJ equations with constants Hbar_i | source | first equation of the system with -nu Delta u + (1/2) abs(P + Du)^2 + V = F[m] + Hbar |
| two Fokker-Planck equations -nu Delta m - div(m (P + Du)) = 0 | source | second equation |
| hmon: m1 not equal m2 implies the integral over the cell of (F m1 - F m2)(m1 - m2) > 0 | source | strict Lasry-Lions monotonicity, required only for the pair of solutions (weaker than for all pairs, so the theorem is stronger) |
| conclusion m1 = m2, u1 = u2, Hbar1 = Hbar2 | source | uniqueness of (u, m) and of the ergodic constant |

## Own check of the mathematics
Let u~ = u1 - u2, m~ = m1 - m2. Subtracting the HJ equations: -nu Delta u~ + (1/2)(abs(P + Du1)^2 - abs(P + Du2)^2) = F[m1] - F[m2] + (Hbar1 - Hbar2). Multiply by m~ and integrate over the cell; the Hbar term vanishes since the integral of m~ is 0. Subtract the Fokker-Planck equations: -nu Delta m~ - div(m1 (P + Du1) - m2 (P + Du2)) = 0, multiply by u~ and integrate (periodic integration by parts). The viscous terms cancel for any nu: integral of -nu Delta u~ m~ equals integral of -nu Delta m~ u~. The remaining identity is integral of (F[m1] - F[m2]) m~ + integral of ((m1 + m2)/2) abs(Du~)^2 = 0, from the algebra m~ (abs(P + Du1)^2 - abs(P + Du2)^2)/2 - Du~ . (m1 (P + Du1) - m2 (P + Du2)) = -((m1 + m2)/2) abs(Du~)^2. If m1 not equal m2 the first integral is strictly positive and the second is nonnegative, contradiction; so m1 = m2 = m, then the integral of m abs(Du~)^2 = 0 with m > 0 gives Du~ = 0, hence u~ is constant, zero by the zero-mean normalization, and the HJ equation gives Hbar1 = Hbar2. All integrals are of smooth periodic functions (F[m_i] equals a smooth periodic expression by the HJ equation), so they are genuine. The statement is true as written (also for nu < 0, which the Lean theorem does not require).

## Note against Lean
torus_quadratic_mfg_uniqueness has exactly these hypotheses, with Laplacian as trace of fderiv (gradient u) and divergence as trace of fderiv of the vector field; hnu is carried but unused. Junk values: gradient and fderiv are of C^infinity functions (genuine); F's integrability is as argued; the monotonicity integral is positive by hypothesis (strict inequality, so it cannot be a junk zero). Vacuity: satisfiable (the two Gibbs solutions notes, with F = sigma ln m).

Verdict: PASS
