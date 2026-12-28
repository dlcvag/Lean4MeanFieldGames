# Fidelity audit (claude, claude-audit-e): Stationary-Discounted-HJB-Comparison

Fingerprint 4fab4ef8e56145b7582592d19eaf15ac2b4a29e9368824fdbc9f41197b0738ff, audited on main on 5 December 2026.

## Premises from the source
The note is tagged `project-lemma` and its Fidelity section says no source prints the statement. I checked the cited context, Evans 2010 (literature/books/foundations/Evans2010.pdf), section 10.4, Problems 10-11, printed pp. 605-606: Problem 10 defines the infinite-horizon discounted value function u(x) = inf of the integral of e^{-lambda s} r(x(s),alpha(s)) ds on R^n (f, r as in section 10.3, lambda > 0) and asks for boundedness, Lipschitz and Holder continuity; Problem 11 asks to prove that u is a viscosity solution of lambda u - min_a {f(x,a).Du + r(x,a)} = 0 in R^n. Neither states a comparison principle, so the note's description is accurate and Evans is context only. The setting compared against is the classical discounted stationary equation gamma u - nu Lap u + H(x,Du) on the torus, as in the time-dependent comparison principle of Gomes-Pimentel-Voskanyan 2016, Proposition 3.1, printed p. 19 (a maximum-principle argument for classical solutions on T^d).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N | ruled (plan.md section 7, "A project lemma may be approved") | dimension |
| gamma with hgamma : 0 < gamma | ruled (plan.md section 7, "A project lemma may be approved") | the discount rate; strict positivity is needed (gamma = 0 fails: u1 = 1, u2 = 0, H = 0) |
| nu with hnu : 0 <= nu | ruled (plan.md section 7, "A project lemma may be approved") | the viscosity; the sign is needed at a maximum point |
| H : R^d -> R^d -> R, arbitrary | ruled (plan.md section 7, "A project lemma may be approved") | no regularity or convexity is needed (sketch) |
| u1, u2 : R^d -> R with hu1_per, hu2_per (Z^d-periodic) and hu1_reg, hu2_reg (C^2) | ruled (plan.md section 7, "A project lemma may be approved") | periodic classical sub- and supersolution |
| hsub: for every x, gamma u1 - nu Lap u1 + H(x,Du1) <= gamma u2 - nu Lap u2 + H(x,Du2) | ruled (plan.md section 7, "A project lemma may be approved") | the comparison hypothesis, written as one inequality between the two operators |
| x and conclusion u1 x <= u2 x | ruled (plan.md section 7, "A project lemma may be approved") | the comparison |

## Own check of the mathematics (project-lemma proof sketch)
w = u1 - u2 is continuous and Z^d-periodic, so it attains its maximum at some x0 (on the compact closed unit cell). There Dw(x0) = 0, so Du1(x0) = Du2(x0) and the H terms are equal, and Lap w(x0) <= 0 (second-order condition for C^2). hsub at x0 gives gamma w(x0) <= nu Lap w(x0) <= 0 (nu >= 0), so w(x0) <= 0 (gamma > 0) and w <= 0 everywhere. True; d = 0 is trivial. No property of H is used.

## Note against Lean
`MFG.Uniqueness.stationary_discounted_hjb_comparison` has exactly the note's binders: hgamma, hnu, H, u1, u2, periodicity, ContDiff 2, hsub for every x with `spatialLaplacian` and `spatialGrad`, and the pointwise conclusion for an arbitrary x. `IsPeriodic` is Z^d-lattice invariance; `spatialGrad` and `spatialLaplacian` use `partialDeriv i f x = fderiv f x (e_i)`, genuine since u1, u2 are C^2.

Vacuity: u1 = u2 = 0, gamma = 1, nu = 0, H = 0 satisfy everything; also nontrivial instances such as u1 = -1, u2 = 0. Junk values: no integral or division; derivatives genuine. Definitions: as their docstrings say. Constants: none. Weak target: a stated project lemma, tagged `project-lemma`, with Fidelity saying no source prints it. Readability: fine.

`mfg.py coherence` prints no warning for this note or its declarations.

Verdict: PASS
