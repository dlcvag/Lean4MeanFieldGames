# Fidelity comparison: Lp-Intermediate-Convergence

Auditor: claude (Anthropic family), 2026-11-22.

Re-audit. What changed since the earlier audit: the citation is now corrected to Exercise 4.5 part 3 (printed p. 119) and the Fidelity section admits the Lean assumes a bound on g that the exercise derives; but the Lean is unchanged, the note is not tagged `project-lemma`, and the Fidelity section still misdescribes the exercise's exponents. The earlier objection stands, in a changed form.

## Source premises (reconstructed before reading the Lean)

Brezis, Exercise 4.5, part 3, printed p. 119 (PDF 134, read): 1 <= p < infinity, 1 <= q <= infinity; f_n in L^p intersect L^q, f in L^p, f_n -> f in L^p, norm of f_n in L^q <= C; then f is in L^r and f_n -> f in L^r for every r between p and q, r != q. No bound on f is assumed (it is derived, e.g. by an a.e. subsequence and Fatou), and q may lie on either side of p. Sigma-finiteness is the standing assumption of the exercises (p. 118).

## Binder table (tendsto_eLpNorm_of_tendsto_eLpNorm_of_le)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| alpha, mu any measure; E a normed group | ruled | More general than the source's sigma-finite real-valued setting: plan.md section 14 (The setting); the interpolation argument below uses only Holder. |
| p q r C, hC : C != top | typing | Exponents and a finite constant. |
| hp : 1 <= p | source | 1 <= p in the exercise (with hpq, hqr it forces p < infinity). |
| hpq : p <= q, hqr : q < r | excess | In the exercise's letters this is p <= r_src < q_src. The exercise also allows q_src < p (example p = 2, q_src = 1, bound in L^1, conclusion in L^r for 1 < r <= 2). The note does not say the other ordering is omitted, and its Fidelity section says Brezis writes p < r < q. No ruling applies because the note is neither tagged as a project lemma nor presented as a stepping stone. |
| hconv : eLpNorm (f n - g) p mu -> 0 | source | f_n -> f in L^p. |
| hf : for all n, eLpNorm (f n) r mu <= C | source | The bound on f_n in L^q (exercise letters). |
| hg : eLpNorm g r mu <= C | excess | The exercise assumes no bound on f; it derives f in L^q. Counterexample to necessity: none needed, since the exercise's statement without hg is true; the Lean version assumes more. No ruling applies for the same reason as above. |
| conclusion eLpNorm (f n - g) q mu -> 0 | source | f_n -> f in L^r. The exercise also asserts f in L^r, not stated here (follows from hg and Holder). |

## Proof sketch (the statement is true)

h_n = f_n - g has norm in L^r at most 2C by the triangle inequality, so the Sub note's theorem applies; or directly Holder interpolation as in the sibling note.

## Traps

- Junk values: eLpNorm <= C with C finite and r >= 1 forces a.e. strong measurability of f_n and g, so f_n - g is measurable and every norm is genuine.
- Vacuity: satisfiable (f_n = g in L^r).
- Mathlib restatement: no.

Verdict: FAIL

Reasons: (1) the note is a derived result with an extra hypothesis (hg) and one ordering of the exponents, citing Exercise 4.5.3 as "nearest printed result", but it is not tagged `project-lemma` and does not say plainly that it has no printed source or that it proves less than the exercise; (2) its Fidelity section says "Brezis writes p < r < q", which misdescribes the exercise ("between p and q", either order), and never says the other ordering is omitted. Smallest fix: add the tag `project-lemma` and a sentence "no source prints this form; it follows from [[Lp-Intermediate-Convergence-Sub]] and the triangle inequality", and correct the description of the exercise's exponents. Alternatively drop hg by proving f in L^r via Fatou and cover both orderings.
