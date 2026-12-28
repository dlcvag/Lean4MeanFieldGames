# Fidelity comparison: Lp-Intermediate-Convergence-Sub

Auditor: claude (Anthropic family), 2026-11-22.

Re-audit. What changed since the earlier audit: the earlier FAIL was a wrong citation (Exercise 4.16) presented without saying the statement is not printed; the note now cites Exercise 4.5 part 3 (printed p. 119), says plainly it is a project lemma, and carries the tag `project-lemma`. The earlier objection no longer stands. One Fidelity error remains and is reported below, not a blocker.

## Source premises (reconstructed before reading the Lean)

Brezis, Exercise 4.5, part 3, printed p. 119 (PDF 134, read; offset 15 confirmed): 1 <= p < infinity, 1 <= q <= infinity; (f_n) a sequence in L^p intersect L^q, f in L^p, f_n -> f in L^p, norm of f_n in L^q <= C; prove f in L^r and f_n -> f in L^r for every r between p and q, r != q. (The exercises assume Omega sigma-finite, printed p. 118.) The note's statement (a bound on the norm of f_n - g itself, a measure space, normed-group values) is not printed; it is the case "limit 0" of the exercise applied to f_n - g, in the ordering where the note's q lies between the note's p and r (source letters swapped: the note's r is the exercise's q, the note's q is the exercise's r).

## Binder table (tendsto_eLpNorm_of_tendsto_eLpNorm_of_sub_le)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| alpha, MeasurableSpace alpha, mu (any measure) | ruled | Project lemma, no printed source for this exact form; arbitrary measure instead of sigma-finite is plan.md section 14 (The setting); the interpolation proof below uses only Holder. |
| E with NormedAddCommGroup | ruled | Project lemma; normed-group values instead of real values, plan.md section 14 (The setting); the proof applies to the nonnegative functions norm of (f_n - g). |
| p q r C : ENNReal, hC : C != top | typing | Exponents and a finite constant. |
| hp : 1 <= p | ruled | Project lemma, decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas); matches 1 <= p of the exercise. |
| hpq : p <= q, hqr : q < r | ruled | Project lemma, same decision; exponents 1 <= p <= q < r <= infinity, including r = infinity. |
| f : N -> alpha -> E, g : alpha -> E | typing | Sequence and limit. |
| hconv : eLpNorm (f n - g) p mu -> 0 | ruled | Project lemma, same decision; convergence in L^p as in the exercise. |
| hbdd : for all n, eLpNorm (f n - g) r mu <= C | ruled | Project lemma, same decision; the exercise's bound on norm of f_n in L^q, here applied to the difference. |
| conclusion: eLpNorm (f n - g) q mu -> 0 | ruled | Project lemma, same decision; the exercise's conclusion in L^r. |

## Proof sketch (required for a project lemma)

Put h_n = f_n - g. The hypothesis eLpNorm h_n r <= C < infinity with Mathlib's convention (eLpNorm is infinity for a function that is not a.e. strongly measurable, `eLpNorm_of_not_aestronglyMeasurable`) forces h_n to be a.e. strongly measurable, so all norms are genuine. If q = p the conclusion is the hypothesis. If p < q < r <= infinity pick theta in (0, 1) with 1/q = theta/p + (1 - theta)/r (possible since 1/r < 1/q < 1/p). Holder (Lyapunov interpolation) gives norm of h_n in L^q <= (norm in L^p)^theta (norm in L^r)^(1 - theta) <= (norm in L^p)^theta C^(1 - theta) -> 0. True also for r = infinity (theta = p/q).

## Traps

- Junk values: none; see the measurability remark; the statement is read for measurable functions and is true.
- Vacuity: satisfiable (f_n = g).
- Mathlib restatement: no (uses the project's Lyapunov interpolation).
- Constants: C is a hypothesis fixed before n; nothing else.

Verdict: PASS

Reasons: a tagged project lemma with a plain Fidelity statement and a correct proof sketch. Fidelity error to correct (not a blocker for a project lemma): "Brezis's exponents are p < r < q" misdescribes the exercise, which says only "r between p and q" and allows q < p (for example p = 2, q = 1); this lemma covers one ordering. Also remove the history sentence about the note previously citing Exercise 4.16.
