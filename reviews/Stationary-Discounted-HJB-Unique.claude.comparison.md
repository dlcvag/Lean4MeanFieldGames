# Fidelity audit (claude, claude-audit-e): Stationary-Discounted-HJB-Unique

Fingerprint ba8a13cd99f40c1c8e29bdcb85ea4ce86f1dfae508dc0b9c6536bdbcfff305f5, audited on main on 5 December 2026.

## Premises from the source
The note is tagged `project-lemma`; its Fidelity says no source prints it. The cited context, Evans 2010 (literature/books/foundations/Evans2010.pdf), section 10.4, Problems 10-11, printed pp. 605-606, concerns the discounted value function u(x) = inf of the integral of e^{-lambda s} r ds on R^n (boundedness, Lipschitz/Holder regularity, and that u is a viscosity solution of lambda u - min_a {f.Du + r} = 0); it states no uniqueness, so Evans is context only, as the note says. The setting compared against is the classical periodic discounted equation gamma u - nu Lap u + H(x,Du) = V(x).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N | ruled (plan.md section 7, "A project lemma may be approved") | dimension |
| gamma with hgamma : 0 < gamma | ruled (plan.md section 7, "A project lemma may be approved") | discount rate; needed (gamma = 0, H = 0, V = 0 admits all constants) |
| nu with hnu : 0 <= nu | ruled (plan.md section 7, "A project lemma may be approved") | viscosity; sign needed in the maximum principle |
| H : R^d -> R^d -> R and V : R^d -> R, arbitrary | ruled (plan.md section 7, "A project lemma may be approved") | no regularity, periodicity or convexity needed (sketch) |
| u1, u2 with hu1_per, hu2_per (Z^d-periodic) and hu1_reg, hu2_reg (C^2) | ruled (plan.md section 7, "A project lemma may be approved") | the two periodic classical solutions |
| hHJB1, hHJB2: gamma u_k - nu Lap u_k + H(x,Du_k) = V(x) for every x | ruled (plan.md section 7, "A project lemma may be approved") | the equation |
| conclusion u1 = u2 | ruled (plan.md section 7, "A project lemma may be approved") | uniqueness |

## Own check of the mathematics (project-lemma proof sketch)
The two equations give the inequality of the comparison note in both directions. At a maximum x0 of w = u1 - u2 (exists by periodicity and continuity), Dw = 0 cancels the H terms and Lap w <= 0, so gamma w(x0) = nu Lap w(x0) <= 0, whence w <= 0; at a minimum, likewise w >= 0. So u1 = u2. True, and nothing about H or V is used. The Fidelity's example (f = 0, r = sin x, value function sin(x)/lambda, which is in fact periodic on R with period 2 pi but not Z^d-periodic) only illustrates the scope and does not affect the statement.

## Note against Lean
`MFG.Uniqueness.stationary_discounted_hjb_unique` has exactly the note's binders and the function equality `u1 = u2` as conclusion. `IsPeriodic`, `spatialGrad`, `spatialLaplacian` as in the comparison note; derivatives are genuine by C^2.

Vacuity: u1 = u2 = 0, V = 0, H = 0, gamma = 1, nu = 0. Junk values: none (no integral or division; derivatives genuine). Definitions: as documented. Constants: none. Weak target: a project lemma, tagged, stated as such. Readability: fine.

`mfg.py coherence` prints no warning for this note or its declarations.

Verdict: PASS
