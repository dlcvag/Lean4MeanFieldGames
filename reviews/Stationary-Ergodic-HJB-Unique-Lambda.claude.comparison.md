# Fidelity audit (claude, claude-audit-e): Stationary-Ergodic-HJB-Unique-Lambda

Fingerprint df06c29b276cacc89b1522ff8f8073f7e209232d8d6730fcad3fa053cae3dcd8, audited on main on 5 December 2026.

## Premises from the source
The note is tagged `project-lemma`; its Fidelity says no source prints it. The cited context, Gomes-Pimentel-Voskanyan 2016 (literature/books/GomesPimentelVoskanyan2016.pdf), Chapter 3, (3.2), printed p. 19: a stationary periodic solution is a pair (u, Hbar), Hbar in R, u : T^d -> R, with -epsilon Lap u + H(x,Du) = Hbar on T^d; and (1.3), printed p. 9, the stationary MFG system. No uniqueness assertion for the constant is printed there, as the note says. The setting compared against: periodic classical solutions of -nu Lap u + H(x,Du) + lambda = V(x), nu >= 0 (the source's epsilon >= 0, with lambda = -Hbar and V collecting the x-dependent right-hand side).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N | ruled (plan.md section 7, "A project lemma may be approved") | dimension |
| nu with hnu : 0 <= nu | ruled (plan.md section 7, "A project lemma may be approved") | the viscosity epsilon >= 0; the sign is used at extremum points |
| H : R^d -> R^d -> R and V : R^d -> R, arbitrary | ruled (plan.md section 7, "A project lemma may be approved") | no regularity, periodicity or convexity needed (sketch) |
| u1, u2 with hu1_per, hu2_per (Z^d-periodic) and hu1_reg, hu2_reg (C^2) | ruled (plan.md section 7, "A project lemma may be approved") | periodic classical solutions |
| lam1, lam2 : R | ruled (plan.md section 7, "A project lemma may be approved") | the ergodic constants |
| hHJB1, hHJB2: -nu Lap u_k + H(x,Du_k) + lam_k = V(x) for every x | ruled (plan.md section 7, "A project lemma may be approved") | the stationary equation with constant |
| conclusion lam1 = lam2 | ruled (plan.md section 7, "A project lemma may be approved") | uniqueness of the constant |

## Own check of the mathematics (project-lemma proof sketch)
Subtracting the equations: lam1 - lam2 = nu Lap w + H(x,Du2) - H(x,Du1), with w = u1 - u2 periodic and C^2. At a maximum x0 of w, Dw = 0 cancels the H terms and Lap w <= 0, so lam1 - lam2 <= 0; at a minimum, lam1 - lam2 >= 0. Hence lam1 = lam2. True; no property of H or V is used.

## Note against Lean
`MFG.Uniqueness.stationary_ergodic_hjb_unique_lambda` has exactly the note's binders (hnu, H, V, u1, u2, lam1, lam2, periodicity, C^2, the two equations for every x) and the conclusion `lam1 = lam2`. `IsPeriodic`, `spatialGrad`, `spatialLaplacian` as documented; derivatives genuine by C^2.

Vacuity: u1 = u2 = 0, lam1 = lam2 = 0, H = 0, V = 0, nu = 0. Junk values: none. Definitions: as documented. Constants: none. Weak target: a project lemma, tagged, stated as such; it is a component of the stationary MFG uniqueness note. Readability: fine.

`mfg.py coherence` prints no warning for this note or its declarations.

Verdict: PASS
