# Fidelity audit (claude, claude-audit-e): Stationary-MFG-Unique-Density

Fingerprint 63a12e064c97a3ed123ed14251b9b6b0d50410e493d9322a62b1cda36f86fc61, audited on main on 5 December 2026.

## Premises from the source
Gomes-Pimentel-Voskanyan 2016 (literature/books/GomesPimentelVoskanyan2016.pdf): the stationary system (1.3), printed p. 9, |Du|^2/2 + V(x) = epsilon Lap u + F(x,m) + Hbar, -div(m Du) = epsilon Lap m, with (u, m, Hbar), u, m : T^d -> R, m >= 0, integral of m = 1, epsilon >= 0; and section 1.1.5, (1.22) and Theorem 1.3, printed p. 13 (time-dependent uniqueness of classical solutions under the strict Lasry-Lions condition, non-local F, "the local case is analogous"; the proof pairs the equations and uses a nonnegative Bregman term weighted by the densities). The note's stated target is plan.md section 14, "Representative MFG target": on the torus, -nu Lap u + H(x,Du) + lambda = F(x,m) and the weak Fokker-Planck equation integral of m(-nu Lap phi + DpH(x,Du).D phi) = 0 for all phi in C^2, with nu > 0, u in C^2, m continuous, m >= 0, integral of m = 1, lambda in R, H C^1 and convex in p, F strictly monotone (integral of (F(x,m1) - F(x,m2))(m1 - m2) > 0 for admissible m1 != m2); conclusion m1 = m2. Quantifiers: the hypotheses on H and F are universal; the two solutions are arbitrary.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N | source | dimension |
| nu : R, no sign | ruled (plan.md section 14) | generalization of nu > 0 (target) and epsilon >= 0 (GPV); my sketch uses no sign of nu |
| H0 : R^d -> R^d -> R, DpH0 : R^d -> R^d -> R^d with hH0_conv (supporting-hyperplane inequality) | ruled (plan.md section 14) | generalization of "H C^1 and convex in p" (then DpH0 = the p-gradient satisfies the inequality); the sketch uses only the inequality |
| hH0_cont, hDpH0_cont: x -> H0(x, Du(x)) and x -> DpH0(x, Du(x))_i continuous for each C^2 u | typing | regularity that makes the integrands continuous, implied by the target's H in C^1; used only for integrability |
| F : R^d -> R -> R local, with hF_cont (x -> F(x, m(x)) continuous for continuous m) | ruled (plan.md section 7, "A stepping stone may be approved") | the target is local; GPV states the non-local case and calls the local case analogous; the note's Fidelity "Restricted case" paragraph says the non-local coupling is not covered and the note proves less; the Statement shows the local F(x, m(x)) |
| u1 u2 m1 m2 with periodicity (hu_per, hm_per), hu_reg (C^2), hm_cont (continuous) | standing | the torus setting and the target's regularity (u in C^2, m continuous) |
| hm1_nonneg, hm2_nonneg | source | m >= 0 |
| hm1_mass, hm2_mass: cell integral of m_k = 1 | source | integral of m = 1 |
| lam1, lam2 : R | source | the ergodic constants |
| hF_strict: if m1 != m2 somewhere, the cell integral of (F(m1) - F(m2))(m1 - m2) is > 0 | source | the target's strict monotonicity applied to the given pair, as the proof uses it; the universal condition implies it, so the Lean hypothesis is weaker |
| hHJB1, hHJB2 for every x | source | -nu Lap u_k + H0(x,Du_k) + lam_k = F(x, m_k(x)) |
| hFP1, hFP2 for every periodic C^2 phi | source | the weak Fokker-Planck equation of the target (phi in C^2 of the torus = periodic C^2) |
| conclusion m1 = m2 | source | the target's conclusion |

## Own check of the mathematics
Let w = u1 - u2 (periodic, C^2), an admissible test function. hFP1 - hFP2 at phi = w gives the cell integral of (m1 - m2)(-nu Lap w) + (m1 b1 - m2 b2).Dw = 0, with b_k = DpH0(x, Du_k). The HJB difference gives -nu Lap w = (F1 - F2) - (H1 - H2) - (lam1 - lam2) pointwise. The lam term integrates to (lam1 - lam2)(1 - 1) = 0. Rearranging, cell integral of (F1 - F2)(m1 - m2) + m1 B(Du2, Du1) + m2 B(Du1, Du2) = 0, with B(q,p) = H0(q) - H0(p) - DpH0(p).(q - p) >= 0 (hH0_conv) and m_k >= 0. All integrands are continuous on the bounded cell (hm_cont, hH0_cont, hDpH0_cont, hF_cont, C^2), so the splits are legitimate. Hence the coupling integral is <= 0, and hF_strict forces m1 = m2. No sign of nu is needed. True.

## Note against Lean
`MFG.Uniqueness.stationary_mfg_unique_density` matches the note binder by binder (table). `euclideanCell d` = (0,1]^d; `IsPeriodic` = Z^d invariance; `spatialGrad`, `spatialLaplacian`, `partialDeriv` classical, genuine on C^2 functions; the conclusion is the function equality m1 = m2.

Vacuity: the note's constant equilibrium (u = 0, m = 1, lam = 1, H0 = |p|^2/2, DpH0 = p, F(x,r) = r) satisfies all hypotheses (hm_mass: the cell has volume 1). Junk values: every integral in a hypothesis has a continuous integrand on a bounded set, so it is genuine; a junk 0 in hF_strict or hFP cannot arise. Definitions: as documented. Constants: none. Weak target: the full density uniqueness of the representative target, with the local restriction stated. Readability: the hH0_cont/hDpH0_cont/hF_cont phrasing is unusual but plain (continuity along C^2 gradients and continuous densities).

`mfg.py coherence` prints no warning for this note or its declarations.

Verdict: PASS
