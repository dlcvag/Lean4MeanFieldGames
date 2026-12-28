# Fidelity comparison: Box-C1-Poincare-Wirtinger

Auditor: claude (Anthropic family), 4 December 2026. Rewritten from scratch; it replaces
this file's objection of 22 November 2026. Both reasons for that objection have been
addressed: the note now carries the tag `project-lemma` and says plainly that no source
prints the box result, and the endpoint p = infinity is now the separate note
Box-C1-Poincare-Wirtinger-Top, with its own challenge target
`box_c1_poincare_wirtinger_top` and the same constant.

## Source premises (written before reading the note's Lean or the challenge)

Evans, Partial Differential Equations (2010), Section 5.8.1, Theorem 1 (Poincare's
inequality), printed p. 290, PDF p. 305; the page image was read.

- U is a bounded, connected, open subset of R^n with C^1 boundary.
- 1 <= p <= infinity: the endpoint p = infinity is included.
- There is a constant C depending only on n, p and U.
- For each u in W^{1,p}(U): the L^p(U) norm of u - (u)_U is at most C times the L^p(U)
  norm of Du, where (u)_U is the average of u over U.
- Standing conventions: real-valued functions, Lebesgue measure, |Du| the Euclidean norm
  of the weak gradient.

A nondegenerate box in dimension n >= 2 has corners, so its interior is not a C^1 domain:
the box statement is not a special case of Theorem 1. It is a box analogue, a project lemma
in the sense of the decision of 22 November 2026.

## Note against source

The Statement is restricted to C^1 functions near a closed box and to 1 <= p < infinity,
with an explicit constant 2^n (sum of side lengths). The title names both restrictions
(C^1, box). The Fidelity section states Evans's theorem, its hypotheses and exponent range
including p = infinity, says the box result is not a specialization, that no source prints
it, and that it is a project lemma; the front matter carries `project-lemma`. The endpoint
p = infinity is the separate note Box-C1-Poincare-Wirtinger-Top (present in this branch,
same constant), and the challenge file states the target `box_c1_poincare_wirtinger_top`.
Plan.md section 14 (Endpoints) allows exactly this: where a different proof is needed, the
endpoint is a separate result. So nothing is lost: the two notes together cover
1 <= p <= infinity. (On this branch the Lean proof of the p = infinity target is not yet in
`lean/`; that is a matter for the other note, not for the fidelity of this one.)

## Note against Lean

The challenge `Challenges.AnalysisBase.Sobolev.BoxPoincare.box_c1_poincare_wirtinger` and
the library theorem `AnalysisBase.Sobolev.box_c1_poincare_wirtinger` have the same
signature, which is the one in the note's generated section. Quantifiers, exponents and
endpoints agree with the Statement: n : N (n = 0 allowed), a <= b coordinatewise,
1 <= p, p != infinity, u : (Fin n -> R) -> R with ContDiffAt R 1 at every point of the
closed box (equivalently C^1 on an open neighbourhood of it), the mean is Mathlib's set
average over `Icc a b`, and all norms are `eLpNorm` for `volume.restrict (Icc a b)`. The
partial derivative is `fderiv R u x (Pi.single i 1)`, i.e. Du(x) e_i.

## Binder table (box_c1_poincare_wirtinger)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` | source | The dimension n of Evans; n = 0 is a harmless degenerate case stated in the Statement (u equals its mean). |
| `a b : Fin n → ℝ`, `hle : a ≤ b` (the closed box `Icc a b` in place of a C^1 domain U) | ruled (owner decision of 22 November 2026, plan.md section 7, Restricted statements and project lemmas) | A box in place of a general domain; title and Statement name it, Fidelity says it is not a case of Evans's theorem and is a project lemma, tag present. Null boxes are included, and the inequality is true there (left side 0). |
| `p : ℝ≥0∞`, `hp : 1 ≤ p` | source | Evans: 1 <= p. |
| `hp_top : p ≠ ⊤` | ruled (plan.md section 14, Endpoints) | The endpoint is a separate result, Box-C1-Poincare-Wirtinger-Top, with the same constant, and the note says so. |
| `u : (Fin n → ℝ) → ℝ` | standing | Real-valued functions; defining u on all of R^n is harmless since only values on the box enter. |
| `hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x` | ruled (owner decision of 22 November 2026, plan.md section 7, Restricted statements and project lemmas) | C^1 near the closed box in place of W^{1,p}(U): a smaller function class, named in the title and Statement. |
| mean `⨍ y in Icc a b, u y` | standing | The average (u)_U of Evans; for a null box it is 0 by Mathlib's convention, which the Statement states explicitly, and the left side is then 0 anyway. |
| constant `2 ^ n * ∑ j, ofReal (b j - a j)` | ruled (owner decision of 22 November 2026, plan.md section 7, Restricted statements and project lemmas) | An explicit constant depending only on n and the box, in place of C(n, p, U): a stronger conclusion, true by the sketch below. |
| right side `∑ i, eLpNorm (∂_i u) p` | source | Comparable to the L^p norm of the Euclidean gradient with factors depending only on n, and dominates it; the source's right-hand side in coordinate form. |
| conclusion `eLpNorm (u - mean) p (volume.restrict (Icc a b)) ≤ …` | source | Evans's inequality (1) on the box. |

## Own proof sketch (truth of the statement as mathematics)

Let l_k = b_k - a_k. If some l_k = 0 (n >= 1), the restricted measure is zero and the left
side is 0. If n = 0 the box is a point, u equals its mean, and both sides are 0. Otherwise
let A_k average in the k-th variable over [a_k, b_k]; by Jensen and Fubini each A_k is an
L^p(Q) contraction, the A_k commute, and A_1...A_n u is the mean. Then
u - mean = sum over k of A_1...A_{k-1}(u - A_k u). In one variable,
|f(s) - avg f| <= integral of |f'| <= l^{1-1/p} ||f'||_{L^p}, so
||u - A_k u||_{L^p(Q)} <= l_k ||d_k u||_{L^p(Q)}. Hence
||u - mean||_p <= sum_k l_k ||d_k u||_p <= (sum_j l_j)(sum_i ||d_i u||_p) <= 2^n (sum_j l_j)
(sum_i ||d_i u||_p). The constant does not depend on p or u, which is at least as strong as
the source's dependence on n, p and U.

## Constants and witnesses

The constant 2^n (sum of side lengths) depends only on n and the box; there are no
existential witnesses. This matches, and strengthens, the source's C(n, p, U).

## Checks

- Vacuity: no. Every hypothesis is satisfiable (u = 0, a = b = 0, p = 1).
- Junk values: `fderiv` is a genuine derivative at every point of the box by `hu`; off the
  box the restricted measure ignores it. u and its partial derivatives are continuous on
  the compact box, so the norms are finite and the integral in the mean is a genuine
  integral. The set average is 0 only for a null box, stated in the Statement. No division
  by zero enters.
- The Statement is true as mathematics as written, including its conventions for null
  boxes and n = 0, which it states.
- Definitions: only Mathlib definitions occur in the signature.
- Readability: each hypothesis has a standard mathematical reading.
- Weak target: no; it is the full Poincare-Wirtinger estimate on a box, for C^1 functions,
  with the endpoint as a companion note.
- Known traps: none apply (no compact support, no duality, scalar-valued).
- `mfg.py coherence` printed no warning for this statement.
- Not a Mathlib restatement.

Verdict: PASS
