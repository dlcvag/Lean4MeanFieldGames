# Fidelity audit (claude, claude-audit-e): Periodic-MFG-Unique-Classical

Fingerprint 432ab9ae35c38bfc9202786e92c5505939429cb29aad6a9048b65103c1a4b1e1, audited on main on 5 December 2026.

## Premises from the source
Gomes-Pimentel-Voskanyan 2016 (literature/books/GomesPimentelVoskanyan2016.pdf), section 1.1, system (1.1)-(1.2), printed p. 9, and section 1.1.5, (1.22) and Theorem 1.3, printed p. 13. Setting: epsilon >= 0 (printed p. 9; epsilon = 0 is first order, p. 10); -u_t + |Du|^2/2 + V(x) = epsilon Lap u + F(x,m), m_t - div(m Du) = epsilon Lap m, with u(x,T) = u_T(x), m(x,0) = m_0(x), m_0 >= 0 of mass 1; periodic setting u, m : T^d x [0,T] -> R with m >= 0; F continuous, the non-local case F : T^d x P -> R being treated "as the local case is analogous". Lasry-Lions condition (1.22): integral of (F(x,m1) - F(x,m2))(m1 - m2) > 0 for every m1 != m2. Theorem 1.3: under (1.22) there is at most one classical solution (u,m) of (1.1)-(1.2); "classical" means C^infinity or at least regular enough (preface). The proof pairs the two equations, uses the quadratic identity (1.24) (a Bregman term weighted by (m1 + m2)/2 >= 0), gets m1 = m2, and then u1 = u2 from uniqueness for the HJ equation.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N; T > 0 (hT) | source | dimension and horizon |
| nu >= 0 (hnu) | source | the source's epsilon >= 0 |
| H0 : R -> R^d -> R^d -> R and DpH0, with hH0_cont (H0 continuous), hDpH0_c1 (DpH0 C^1), hH0_conv (supporting-hyperplane inequality H0(q) >= H0(p) + DpH0(p).(q - p) for t in (0,T)) | ruled (plan.md section 14) | generalization of the source's |p|^2/2 + V(x) (take DpH0 = p, which is C^1 and satisfies the inequality); sketch below: the Bregman form of (1.24) only needs the supporting-hyperplane inequality, and the HJ uniqueness needs no convexity |
| hDpH0_per: x -> DpH0(t,x,p) Z^d-periodic for t in (0,T) | standing | the periodic setting (the source's Hamiltonian lives on T^d); used for the cell integration by parts of the flux |
| F : R -> R^d -> R -> R local, with hF_cont | ruled (plan.md section 7, "A stepping stone may be approved") | the source states the non-local case and calls the local case analogous; the note's Fidelity says non-local couplings are not covered and that the note proves less; time dependence of F is a harmless generalization (sketch below does not use it) |
| u1 u2 m1 m2 : R -> R^d -> R | source | the two solutions |
| hu1_per, hu2_per, hm1_per, hm2_per: slices periodic for t in [0,T] | standing | the source's periodic boundary conditions (functions on T^d) |
| hu1_reg ... hm2_reg: ContDiff 2 on all of R x R^d | ruled (plan.md section 7, "A stepping stone may be approved") | restricted case: the source's "classical" (on [0,T] x T^d, and first-order solutions need not be C^2); the Statement names C^2(R x R^d) and the Fidelity "Restricted case" paragraph says the note proves less |
| hm1_nonneg, hm2_nonneg on [0,T] | standing | the source requires m >= 0 |
| hm0_eq: m1(0,.) = m2(0,.); huT_eq: u1(T,.) = u2(T,.) | source | both solve (1.2) with the same m_0 and u_T; mass 1 of m_0 is not required, a generalization that my sketch does not use |
| hF_strict: if m1 != m2 somewhere in [0,T] x R^d then the space-time integral of (F(m1) - F(m2))(m1 - m2) over (0,T) x (0,1]^d is > 0 | source | the source's (1.22), local version, applied to the pair at hand, which is exactly how the proof uses it; the source's condition for all pairs implies it (by continuity the slices differ on an open time interval, where the integrand's cell integral is > 0, and it is >= 0 elsewhere), so the Lean hypothesis is weaker; the note's Fidelity lists this as a restriction, which is harmless (it is in fact a weakening of the hypothesis) |
| hHJB1, hHJB2 on t in [0,T) | source | the HJ equation of (1.1) with H0 in place of |p|^2/2 + V and nu in place of epsilon; including t = 0 is part of being a classical solution on [0,T] |
| hFP1, hFP2 on t in (0,T) | source | m_t - nu Lap m - div(m DpH0(Du)) = 0, the Fokker-Planck equation with drift DpH0 = Du in the source |
| conclusion u1 = u2 and m1 = m2 on [0,T] x R^d | source | "at most one classical solution" |

## Own check of the mathematics
Pairing: g(t) = integral over the cell of (u1 - u2)(m1 - m2); by the C^2 regularity and periodicity (of u, m and of the flux m DpH0(t,x,Du), using hDpH0_per), g'(t) = -integral of (F(m1) - F(m2))(m1 - m2) - integral of [m1 B(Du2, Du1) + m2 B(Du1, Du2)] for t in (0,T), where B(q,p) = H0(q) - H0(p) - DpH0(p).(q - p) >= 0 by hH0_conv (the nu terms cancel by symmetric integration by parts). g(T) = 0 = g(0) by huT_eq and hm0_eq. With m_k >= 0 the Bregman integral is >= 0, so the coupling integral is <= 0, and hF_strict forces m1 = m2 on [0,T] x R^d. Then w = u1 - u2 solves -w_t - nu Lap w + H0(Du1) - H0(Du2) = 0 on [0,T), w(T) = 0. With z = w + delta t (delta > 0), suppose max of z over [0,T] x cell (attained, by periodicity and continuity) is at t0 < T; there Dz = Dw = 0, so the H0 terms cancel (no convexity or periodicity of H0 needed), Lap z <= 0, z_t <= 0 (one-sided at t0 = 0, where the equation is assumed), so -z_t - nu Lap z >= 0 against = -delta < 0 (using nu >= 0). So z <= delta T, hence w <= 0; symmetrically w >= 0. The statement is true, including the generalizations listed.

## Note against Lean
`MFG.Uniqueness.periodic_mfg_unique_classical` matches the note binder by binder (listed in the table). `IsPeriodic` is Z^d-lattice invariance; `euclideanCell d` is (0,1]^d; `spatialGrad` and `spatialLaplacian` are built from `partialDeriv i f x = fderiv f x (e_i)`, genuine since u_k(t), m_k(t) are C^2; `deriv (fun s => u s x) t` is genuine by joint C^2. Time intervals: periodicity, nonnegativity on Icc 0 T; HJB on Ico 0 T; FP, convexity, DpH0 periodicity on Ioo 0 T; the conclusion on Icc 0 T, as in the note.

Vacuity: the note's constant equilibrium (u = 0, m = 1, H0 = |p|^2/2, DpH0 = p, F(t,x,r) = r - 1) satisfies every hypothesis (hF_strict holds vacuously as m1 = m2; a nontrivial pair is not needed for satisfiability). Junk values: all derivatives genuine by C^2; the integrals in hF_strict are of continuous functions on bounded sets, so they are genuine and a junk 0 cannot occur. Definitions mean what their docstrings say. Constants/witnesses: none. Weak target: the note is the full uniqueness theorem in the stated restricted regime, labelled as a restricted case. Readability: fine.

`mfg.py coherence` prints no warning for this note or its declarations.

Verdict: PASS
