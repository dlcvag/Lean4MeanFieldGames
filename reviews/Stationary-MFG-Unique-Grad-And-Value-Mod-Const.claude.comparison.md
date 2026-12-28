# Fidelity audit (claude, claude-audit-e): Stationary-MFG-Unique-Grad-And-Value-Mod-Const

Fingerprint 137cfeada673935c3b4862db50711348657fcf9cbfc947755de11e80ec92a7fb, audited on main on 5 December 2026.

## Premises from the source
The note is tagged `project-lemma` and its Fidelity says no source prints it. Context checked: Gomes-Pimentel-Voskanyan 2016 (literature/books/GomesPimentelVoskanyan2016.pdf), stationary system (1.3), printed p. 9 ((u, m, Hbar) on T^d, m >= 0, integral of m = 1, quadratic Hamiltonian) and Theorem 1.3, printed p. 13 (uniqueness of the density by the Lasry-Lions argument, non-local F, local case analogous); plan.md section 14 "Representative MFG target", which concludes only m1 = m2 and says uniqueness of u and lambda modulo constants is a separate statement. This note is that separate statement, in a restricted setting: local F, strictly positive densities, strictly convex H0. The note says so in its "Restricted case" paragraph.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N | ruled (plan.md section 7, "A project lemma may be approved") | dimension |
| nu with hnu : 0 <= nu | ruled (plan.md section 7, "A project lemma may be approved") | needed for the ergodic-constant step (maximum principle) |
| H0, DpH0 with hH0_strict_conv (strict supporting-hyperplane inequality for p != q) | ruled (plan.md section 7, "A project lemma may be approved") | strict convexity, which (with m > 0) upgrades m1 = m2 to Du1 = Du2; GPV's |p|^2/2 with DpH0 = p satisfies it |
| hH0_cont, hDpH0_cont, hF_cont | typing | continuity of the integrands, used for integrability and for "zero integral of a continuous nonnegative function" |
| F : R^d -> R -> R local | ruled (plan.md section 7, "A project lemma may be approved") | the local coupling of the representative target; the note's Fidelity records the non-local case is not covered |
| u1 u2 m1 m2 with periodicity, hu_reg (C^2), hm_cont | ruled (plan.md section 7, "A project lemma may be approved") | the torus setting and the target's regularity |
| hm1_pos, hm2_pos: m_k > 0 everywhere | ruled (plan.md section 7, "A project lemma may be approved") | restriction named in the Statement and in the Fidelity "Restricted case" paragraph (source and target ask m >= 0); used for the gradient step |
| hm1_mass, hm2_mass | ruled (plan.md section 7, "A project lemma may be approved") | unit mass |
| lam1, lam2 | ruled (plan.md section 7, "A project lemma may be approved") | ergodic constants |
| hF_strict for the given pair | ruled (plan.md section 7, "A project lemma may be approved") | strict Lasry-Lions monotonicity of the local coupling, for this pair |
| hHJB1, hHJB2, hFP1, hFP2 | ruled (plan.md section 7, "A project lemma may be approved") | the stationary system, HJB pointwise and Fokker-Planck in weak form against periodic C^2 phi |
| conclusion m1 = m2, lam1 = lam2, spatialGrad u1 = spatialGrad u2, exists c with u1 - u2 = c | ruled (plan.md section 7, "A project lemma may be approved") | uniqueness of density, constant, gradient, and value modulo constants |

## Own check of the mathematics (project-lemma proof sketch)
(1) m1 = m2: the Lasry-Lions pairing with w = u1 - u2 (as in Stationary-MFG-Unique-Density) gives cell integral of (F1 - F2)(m1 - m2) + m1 B(Du2,Du1) + m2 B(Du1,Du2) = 0, B >= 0, m_k > 0, so hF_strict forces m1 = m2 (strict convexity implies the weak inequality; B(p,p) = 0 at p = q). (2) lam1 = lam2: with V(x) = F(x, m1(x)) = F(x, m2(x)), both u_k solve -nu Lap u + H0(x,Du) + lam_k = V; at a maximum (minimum) of w, Dw = 0 and Lap w <= 0 (>= 0), and nu >= 0 gives lam1 <= lam2 (>=). (3) With m1 = m2 = m and the coupling term now 0, the cell integral of m [B(Du2,Du1) + B(Du1,Du2)] = 0; the integrand is continuous and >= 0, so it vanishes on the open cell (0,1)^d; m > 0 and strict convexity give Du1 = Du2 on (0,1)^d, hence on its closure by continuity and on R^d by periodicity of the C^1 periodic gradients. (4) D(u1 - u2) = 0 on the connected R^d, so u1 - u2 is constant. True; d = 0 is trivial.

## Note against Lean
`MFG.Uniqueness.stationary_mfg_unique_grad_and_u_mod_const` matches the note binder by binder; the conclusion is the four-part conjunction, with `spatialGrad u1 = spatialGrad u2` as functions and `exists c, forall x, u1 x - u2 x = c`. Definitions as documented; derivatives genuine by C^2.

Vacuity: u = 0, m = 1, lam = 1, H0 = |p|^2/2 (strictly convex: B(q,p) = |q - p|^2/2 > 0 for p != q), DpH0 = p, F(x,r) = r, nu = 0 satisfies everything. Junk values: all integrands continuous on the bounded cell, so integrals are genuine. Constants: c depends on the solutions only, as it must. Weak target: a stated project lemma, tagged, with restrictions named in the Statement (m > 0, strict convexity) and the Fidelity. Readability: fine.

`mfg.py coherence` prints no warning for this note or its declarations.

Verdict: PASS
