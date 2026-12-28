# Fidelity audit (claude): Porretta-Cross-Identity

## Premises from the source
Gomes, Pimentel and Voskanyan 2016, Chapter 6, section 6.8, Lemma 6.15 (printed p. 68). Setting (6.2)-(6.3): epsilon = 1 and V = 0, time-dependent MFG -u_t - Delta u + |Du|^2/2 = F(m), m_t - Delta m - div(m Du) = 0 on T^d x [0,T], with u(x,T) = u_T(x), m(x,0) = m_0(x); "classical solution" means C^infinity with m > 0, F real valued and C^infinity for m > 0, m_0 > 0 with integral 1. Lemma: for phi, psi in C^2, the displayed identity (the two integrals over (0,T) x T^d) holds. The proof multiplies the HJ equation by phi'(u) and the FP equation by psi'(m), rewrites with phi(u) - phi(u_T) and psi(m) - psi(m_0) so that boundary terms cancel, multiplies crosswise and subtracts, and integrates.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N, T > 0 | source | dimension and horizon, T > 0 in (6.2) |
| u, m : C^infinity on R x R^d (ContDiff top of the uncurried function) | source | classical solution is C^infinity; defined on the whole space in Lean to avoid one-sided derivatives at t = 0 and t = T |
| u(t,.) and m(t,.) Z^d-periodic for t in [0,T] | source | functions on T^d |
| m_0, u_T with m 0 = m_0 and u T = u_T | source | initial and terminal data (6.3); periodic as slices |
| F : R -> R arbitrary | source | local coupling F(m); the Lean statement needs no smoothness, positivity, or normalization of F (the source's C^infinity on m > 0, m > 0, m_0 > 0 and integral m_0 = 1 are not used by the identity and are omitted: weaker hypotheses, stronger true statement; see sketch) |
| hhj: HJ equation for all t in [0,T], all x | source | first equation of (6.2) |
| hfp: FP equation for all t in [0,T], all x | source | second equation of (6.2), div(m Du) written as the sum of partial derivatives of m partial_i u |
| phi, psi C^2 : R -> R | source | phi, psi in C^2 as in Lemma 6.15 (the proof prose in the book says convex increasing, which the identity does not need) |

## Sketch that the omitted hypotheses are not needed
With A = phi(u) - phi(u_T), B = psi(m) - psi(m_0) (both C^2 and periodic, A(T) = 0, B(0) = 0), the chain rule gives -A_t - Delta A + Du . DA = [source term 1 depending on phi, F(m), Du, u_T] using the HJ equation (F(m) is replaced by its HJ expression, so F needs no regularity) and B_t - div(B Du) - Delta B = [source term 2] using the FP equation. Multiply the first by B and the second by A, subtract and integrate over (0,T) x cell: periodic integration by parts removes the spatial divergence terms and the time integration of (AB)_t gives A(T)B(T) - A(0)B(0) = 0 - 0 (B(0) = 0, A(T) = 0). This is the identity. No positivity of m is used (psi may be any C^2 function, no division or logarithm appears).

## Note against Lean
Lean: the same hypotheses, with sums over Fin d for Delta, |Du|^2 and divergences; deriv of phi and psi (genuine, they are C^2); partialDeriv of C^infinity slices (genuine); integrals over Ioc 0 T and euclideanCell d, of integrands that are continuous on the compact [0,T] x closed cell (F(m) agrees with a continuous HJ expression), hence integrable, so no integral junk value 0. The identity is stated with the same terms as Lemma 6.15, including the (psi(m) - psi'(m) m) Delta u term and the Delta(psi o m_0), div(psi(m_0) Du) terms. Challenge CrossEstimates states the same signature (checked by the project's gates). n = 0 edge case gives 0 = 0 (note).

## Vacuity and weak target
Hypotheses satisfiable (constant solutions), the statement is the full Lemma 6.15 with no restriction to specific phi, psi. Note that the Lean and the note drop the source's positivity hypotheses (stronger statement, true).

Verdict: PASS
