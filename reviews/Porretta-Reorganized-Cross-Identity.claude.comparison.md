# Fidelity audit (claude, claude-audit-2): Porretta-Reorganized-Cross-Identity

## Premises (from the source, before the Lean)

Gomes, Pimentel and Voskanyan 2016, Chapter 6, Section 6.8, Lemma 6.20 (printed p. 70, text read): for epsilon = 1, V = 0 and (u,m) a solution of (6.2)-(6.3) on T^d x [0,T] (the system -u_t - Delta u + |Du|^2/2 = F(m), m_t - Delta m - div(m Du) = 0, m(.,0) = m0, u(.,T) = uT), for functions phi, psi the identity as printed: the sum of [F(m) phi'(u) psi(m)], [phi'(u)/2 |Du|^2 (psi(m) + psi(m0))], [psi''(m) |Dm|^2 phi(u)], [m psi''(m) Dm.Du phi(u)] (all integrated over (0,T) x T^d) equals the sum of [F(m) phi'(u) psi(m0)], [(phi''(u)(psi(m) - psi(m0)) + (psi(m) - psi'(m) m) phi'(u)) |Du|^2], the terminal integral of (psi(m0) - psi(mT)) phi(uT), and the integral of Delta(psi(m0)) phi(u). In the printed text a line break precedes the terminal integral and its binary plus sign is lost; the proof makes the sign positive. Display (6.20) in the proof of Corollary 6.21 (p. 71) has the opposite sign on the last Delta(psi(m0)) term, an inconsistency with the lemma.

## Independent verification of the identity

With A = phi(u) and B = psi(m) - psi(m0(x)), d/dt of the integral of A B gives, using the equations, A(0)B(0) = 0 (since B(0) = 0) and A(T)B(T) = phi(uT)(psi(mT) - psi(m0)): the integral of phi(uT)(psi(mT) - psi(m0)) over the cell equals the double integral of [phi'(u) u_t B + phi(u) psi'(m) m_t]. Insert u_t = -Delta u + |Du|^2/2 - F(m), m_t = Delta m + div(m Du). Integrate by parts on the torus (periodicity): the term -integral phi'(u) Delta u B gives phi'' |Du|^2 B + phi' psi'(m) Dm.Du - phi' D(psi(m0)).Du, and -integral phi' D(psi(m0)).Du = integral phi(u) Delta(psi(m0)); the term integral phi psi'(m)(Delta m + div(m Du)) gives -phi' psi' Du.Dm - phi' psi' m |Du|^2 - phi psi'' |Dm|^2 - phi psi'' m Dm.Du. The phi' psi' Dm.Du terms cancel, leaving: integral phi(uT)(psi(mT) - psi(m0)) = double integral of [(phi'' B + phi' B/2 - m psi' phi')|Du|^2 - phi' F(m) B - phi psi'' |Dm|^2 - m phi psi'' Dm.Du] + double integral phi(u) Delta(psi(m0)). Moving the F, psi'' terms to the left, adding (phi'/2)|Du|^2 (psi(m) + psi(m0)) to both sides, and using phi' B/2 + phi'(psi(m) + psi(m0))/2 = phi' psi(m), the |Du|^2 coefficient becomes phi'' B + (psi(m) - psi'(m) m) phi', and the terminal term becomes +integral (psi(m0) - psi(mT)) phi(uT), with the term +Delta(psi(m0)) phi(u). This is exactly the Lean statement and Lemma 6.20 with the plus sign restored. The identity is true as stated for smooth periodic (u,m) and C^2 functions phi, psi.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| d natural number, T real with 0 less than T | source | Torus dimension and final time |
| u, m smooth (C infinity on R x R^d) with spatial slices Z^d-periodic for t in [0,T] | source | (u,m) a solution on T^d x [0,T], the book works with smooth solutions; periodicity is the torus |
| m0, mT, uT with m(0,.) = m0, m(T,.) = mT, u(T,.) = uT | source | Initial and terminal data of (6.3) and mT = m(T,.) |
| F : R to R arbitrary | source | The coupling F(m) of the system; no monotonicity is needed for this identity (F(m) equals the smooth left side of the HJ equation, so the integrands are continuous) |
| hhj: -u_t - Delta u + (norm of Du)^2/2 = F(m) on [0,T] x R^d | source | The Hamilton-Jacobi equation (6.2) with epsilon = 1, V = 0 |
| hfp: m_t - Delta m - div(m Du) = 0 on [0,T] x R^d | source | The Fokker-Planck equation (6.2) |
| phi, psi in C^2 | standing | Arbitrary C^2 functions in Lemma 6.15 / 6.20; no convexity or monotonicity is used |

## Theorem verdicts

The source section assumes u, m of class C infinity and m positive; the Lean statement does not assume m positive (the identity does not use it), which only makes the statement more general and true.


Constants: none. Junk values: all deriv and partialDeriv are of C^infinity functions or C^2 compositions (genuine); integrands are continuous on the compact [0,T] x [0,1]^d (the Fenchel-like sums are polynomial in derivatives of smooth functions and F(m) is the smooth left side), so every Bochner integral is of an integrable function; integrals over the half-open cell equal those over the closed cell. No division other than by 2. Edge case d = 0: all spatial sums vanish; both sides reduce to the same expression. Vacuity: constant-density solutions m = c, u(t,x) = uT - F(c)(t - T). The Lean statement agrees with the challenge file. The two misprints (the lost plus sign of the terminal term on p. 70 and the sign of the Delta(psi(m0)) term in display (6.20) on p. 71) are recorded in the note's Fidelity section; the Lean statement uses the plus signs and the true identity above. (Whether they appear in paper_registry/misprints is outside this audit.)

Verdict: PASS
