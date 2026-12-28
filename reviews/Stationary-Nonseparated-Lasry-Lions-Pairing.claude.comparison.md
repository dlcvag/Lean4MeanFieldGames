# Fidelity audit (claude, claude-audit-e): Stationary-Nonseparated-Lasry-Lions-Pairing

Fingerprint f279dd3c0a2ec22bf037f655ef9ff538a34f72d2bd1db86646bfd4005847813f, audited on main on 5 December 2026.

## Premises from the source
The note is tagged `project-lemma` and its Fidelity says no source prints it. Context checked: Ferreira-Gomes-Ucer 2025 (literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex), subsection "Discussion on the Solution Concepts" (subs:solutions): for the discounted first-order system u + H(x,Du,m) = V(x), m - div(m DpH(x,Du,m)) = 1 on T^d, it combines (hmon) with the HJB equation and integrates the transport equation tested with phi = upsilon - u to show a strong solution is a weak (variational-inequality) solution. It does not print the pairing identity of this note, and treats Hamiltonians possibly singular at m = 0 in Sobolev/Lebesgue spaces. So the comparison is against the elementary cross-testing computation for classical periodic solutions.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N; gamma, nu : R (no sign) | ruled (plan.md section 7, "A project lemma may be approved") | the identity is algebraic in gamma and nu; no sign used (sketch) |
| H : R^d -> R^d -> R -> R, DpH : R^d -> R^d -> R -> R^d | ruled (plan.md section 7, "A project lemma may be approved") | general non-separated Hamiltonian with an independent momentum field; no convexity or gradient relation used |
| hH_cont, hDpH_cont: continuity of x -> H(x,Du(x),m(x)) and x -> DpH(x,Du(x),m(x))_i for C^2 u and continuous m | typing | makes the integrands continuous, hence integrable on the bounded cell, so integrals can be split |
| V : R^d -> R, no regularity | ruled (plan.md section 7, "A project lemma may be approved") | it cancels pointwise in the HJB difference |
| G with hG_cont | ruled (plan.md section 7, "A project lemma may be approved") | source density of the Fokker-Planck equation; cancels in the difference |
| u1, u2 with hu_per (periodic) and hu_reg (C^2) | ruled (plan.md section 7, "A project lemma may be approved") | periodicity is what makes phi = u1 - u2 an admissible test function |
| m1, m2 with hm_cont (continuous, not periodic, no sign) | ruled (plan.md section 7, "A project lemma may be approved") | only integrability on the cell is needed |
| lam1, lam2 with hlam_mass: (lam1 - lam2)(cell integral of m1 - cell integral of m2) = 0 | ruled (plan.md section 7, "A project lemma may be approved") | covers both the discounted case (lam1 = lam2) and the ergodic case (equal masses) |
| hHJB1, hHJB2 for every x | ruled (plan.md section 7, "A project lemma may be approved") | gamma u_k - nu Lap u_k + H(x,Du_k,m_k) + lam_k = V |
| hFP1, hFP2 for every periodic C^2 phi | ruled (plan.md section 7, "A project lemma may be approved") | the weak Fokker-Planck equation cell integral of m_k(gamma phi - nu Lap phi + DpH_k . D phi) - G phi = 0 |
| conclusion: cell integral of (-H1 + H2)(m1 - m2) + sum_i (m1 DpH1_i - m2 DpH2_i)(d_i u1 - d_i u2) = 0 | ruled (plan.md section 7, "A project lemma may be approved") | the Lasry-Lions pairing |

## Own check of the mathematics (project-lemma proof sketch)
w = u1 - u2 is periodic and C^2, so it is admissible in hFP1 and hFP2. All integrands are continuous (hm_cont, hG_cont, hDpH_cont, C^2) on the bounded cell, hence integrable, so subtracting gives cell integral of (m1 - m2)(gamma w - nu Lap w) + (m1 DpH1 - m2 DpH2).Dw = 0 (the G w terms cancel). Subtracting the HJB equations pointwise: gamma w - nu Lap w = -(H1 - H2) - (lam1 - lam2) (V cancels, so no regularity of V is needed); the left side is continuous, so (H1 - H2)(m1 - m2) is integrable too. Substituting, cell integral of -(H1 - H2)(m1 - m2) + (m1 DpH1 - m2 DpH2).Dw - (lam1 - lam2)(integral m1 - integral m2) = 0, and the last term vanishes by hlam_mass. This is the conclusion. True for every real gamma, nu, and without periodicity or sign of m.

## Note against Lean
`MFG.Uniqueness.stationary_nonseparated_lasryLions_pairing` matches the note binder by binder; the conclusion's coordinate sum uses `partialDeriv i u1 x - partialDeriv i u2 x`, which equals (Dw)_i as in the note. Definitions as documented; derivatives genuine by C^2.

Vacuity: u = 0, m = 1, gamma = nu = lam = 0, H = 0, DpH = 0, V = G = 0 satisfies everything; a nontrivial instance (gamma = 1, V = 0, G = 1, u = 0, m = 1, H = 0, DpH = 0) also does. Junk values: every integral has a continuous integrand on a bounded set; no division; derivatives genuine. Constants: none. Weak target: a stated project lemma, tagged, with Fidelity saying no source prints it. Readability: fine.

`mfg.py coherence` prints no warning for this note or its declarations.

Verdict: PASS
