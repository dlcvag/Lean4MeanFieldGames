# Fidelity audit (claude, claude-audit-e): Periodic-Weak-Fokker-Planck-Of-Classical

Fingerprint 41a4a124ef7e8bfd2a1c0c09e3c9f1cab8ecd249a073da5afb5e1bcd93e62406, audited on main on 5 December 2026.

## Premises from the source
The note is tagged `project-lemma` and its Fidelity section says no source prints the statement, citing Gomes-Pimentel-Voskanyan 2016 Theorem 1.3 (printed p. 13) and Gomes-Ucer 2026 Lemma 2.2 (label strong.is.weak) as context only. I checked both: GPV's proof of Theorem 1.3 (literature/books/GomesPimentelVoskanyan2016.pdf) multiplies the Fokker-Planck equation m_t - div(m Du) = epsilon Lap m (periodic, epsilon >= 0) by a function and integrates by parts on T^d, and Gomes-Ucer's Lemma strong.is.weak (literature/papers/GomesUcer2026/main.tex) shows an MFG solution solves the variational inequality; neither prints the weak space-time identity as a statement. So the setting to compare against is the classical periodic Fokker-Planck equation m_t - nu Lap m - div(m b) = 0 on (0,T) x T^d with drift b = DpH0(t,x,Du).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N; T with hT : 0 <= T | source | the setting's dimension and horizon (T = 0 allowed: both sides are 0) |
| nu : R, no sign | ruled (plan.md section 7, "A project lemma may be approved") | the identity is linear in nu and needs no sign; covered by my proof sketch |
| DpH0 : R -> R^d -> R^d -> R^d with hDpH0_c1 (C^1) and hDpH0_per (periodic in x for t in (0,T)) | ruled (plan.md section 7, "A project lemma may be approved") | the drift field; C^1 and periodicity make the flux m b a C^1 periodic field, which the integration by parts needs (sketch) |
| u, m : R -> R^d -> R with hu_per, hm_per (periodic slices on [0,T]) and hu_reg, hm_reg (C^2 on R x R^d) | ruled (plan.md section 7, "A project lemma may be approved") | classical periodic regularity; no sign of m is assumed, and none is needed |
| hFP_classical on t in (0,T) | ruled (plan.md section 7, "A project lemma may be approved") | the classical Fokker-Planck equation m_t - nu Lap m - sum_i d_i(m b_i) = 0 |
| phi with hphi_per (periodic slices on [0,T]) and hphi_reg (C^2) | ruled (plan.md section 7, "A project lemma may be approved") | the test function |
| conclusion: cell integral of m(T) phi(T) minus that of m(0) phi(0) equals the integral over (0,T) x (0,1]^d of m (phi_t + nu Lap phi - b . D phi) | ruled (plan.md section 7, "A project lemma may be approved") | the weak space-time identity, checked below |

## Own check of the mathematics (project-lemma proof sketch)
Let g(t) = integral over the cell (0,1]^d of m(t,x) phi(t,x). Since m and phi are C^2 on R x R^d and the cell is bounded, g is C^1 with g'(t) = integral of (m_t phi + m phi_t), and g(T) - g(0) = integral over (0,T) of g' (FTC; T >= 0). For t in (0,T), substitute m_t = nu Lap m + sum_i d_i(m b_i), b(t,x) = DpH0(t,x,Du(t,x)). Integration by parts on the cell for Z^d-periodic C^2 functions gives integral of phi Lap m = integral of m Lap phi (m(t), phi(t) periodic, t in [0,T]). The flux m b is C^1 (m C^2, Du C^1, DpH0 C^1) and periodic (m(t), Du(t) periodic, DpH0 periodic in x for t in (0,T)), so integral of phi d_i(m b_i) = -integral of m b_i d_i phi. Hence g'(t) = integral of m (phi_t + nu Lap phi - b . D phi) for t in (0,T), and the endpoints are a null set. The statement is true for every real nu and without a sign on m, as the note says.

## Note against Lean
`MFG.Uniqueness.periodic_weakFP_of_classical` matches the note: the same hypotheses on the same time sets (periodicity of u, m, phi on Icc 0 T; DpH0 periodicity and the FP equation on Ioo 0 T), the same identity with set integrals over `euclideanCell d` = (0,1]^d and `Set.Ioo 0 T`. `spatialLaplacian`, `spatialGrad` and `partialDeriv` are classical (fderiv along e_i), genuine by C^2; `deriv (fun s => phi s x) t` genuine by C^2.

Vacuity: u = 0, m = 1, DpH0 = 0, T = 1 satisfy all hypotheses (and phi arbitrary C^2 periodic). Junk values: every integrand is continuous on a bounded set, so every integral is genuine; all derivatives are of C^1 or C^2 functions. Definitions: as their docstrings say. Constants: none. Weak target: not applicable; it is a stated project lemma, tagged `project-lemma`, and the Fidelity section says no source prints it. Readability: fine.

`mfg.py coherence` prints no warning for this note or its declarations.

Verdict: PASS
