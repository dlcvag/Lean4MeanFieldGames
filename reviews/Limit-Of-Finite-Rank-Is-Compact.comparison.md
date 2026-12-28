# Fidelity comparison: Limit-Of-Finite-Rank-Is-Compact

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note or the Lean

Source: Brezis (2011), Corollary 6.2, printed p. 157 (PDF p. 172), with the definitions of compact operator and finite rank on the same page and Theorem 6.1 (K(E,F) is closed in L(E,F)). Standing assumption of Chapter 6: E and F are Banach spaces (real). Definition: T in L(E,F) is compact if the closure of T(B_E) is compact in F (norm topology). Finite rank: dim R(T) < infinity. Corollary 6.2: if (T_n) is a sequence of finite-rank operators in L(E,F) and T in L(E,F) with ||T_n - T|| -> 0, then T is compact.

## Binder table (isCompact_closure_image_closedBall_of_tendsto_finiteRank)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E, NormedAddCommGroup E, NormedSpace R E | source | Real normed space underlying Brezis's Banach space E. |
| CompleteSpace E (dropped) | ruled | plan.md section 14 (The setting), line 1004 ("Ask only for the structure the argument uses ... a Banach space where completeness is used"). Proof sketch of the general statement: given eps > 0 choose n with ||T_n - T|| < eps/2. T_n(B_E) is a bounded subset of the finite-dimensional space R(T_n), hence totally bounded, so covered by finitely many balls B(f_i, eps/2). For x in B_E, ||Tx - T_n x|| < eps/2, so T(B_E) lies in the union of B(f_i, eps). Thus T(B_E) is totally bounded, and in the complete space F its closure is compact. No completeness of E is used. |
| F, NormedAddCommGroup F, NormedSpace R F, CompleteSpace F | source | Brezis's Banach space F; completeness of F is used. |
| Tn : N -> E ->L[R] F | source | Sequence in L(E,F). |
| T : E ->L[R] F | source | T in L(E,F). |
| hfin : forall n, FiniteDimensional R (range (Tn n)) | source | Finite rank: dim R(T_n) < infinity. |
| hlim : Tendsto (fun n => ‖Tn n - T‖) atTop (nhds 0) | source | ‖T_n - T‖_{L(E,F)} -> 0. |
| Conclusion: IsCompact (closure (T '' closedBall 0 1)) | source | Brezis's definition of compact operator (closure of T(B_E) compact). |

## Constants and witnesses

None. Matches the source.

## Traps

- Junk values: none. The operator norm of Tn n - T is a genuine norm of a continuous linear map.
- Closure in the right topology: closure in F's norm topology, as in the book.
- Vacuity: Tn = T = 0 satisfies everything. The hypotheses are satisfiable and nontrivial (e.g. Tn = truncation of a diagonal operator).
- Restriction of class: none; the Lean class is larger than the book's (E not required complete). Dropping completeness of E is a generalization, classified `ruled` with the sketch above.
- Extra hypotheses: none.
- Statement stands alone: yes. B_E is defined, T_n(E) finite-dimensional, operator norm convergence. All in LaTeX. True as mathematics without any Lean convention (the Statement says "closure ... is compact").
- restates_mathlib: yes. The proof is `isCompactOperator_of_tendsto` and `isCompactOperator_of_finiteDimensional_range` together with `isCompactOperator_iff_isCompact_closure_image_closedBall`: a handful of Mathlib lemmas. The note should carry `restates_mathlib` naming `isCompactOperator_of_tendsto` (with `isCompactOperator_of_finiteDimensional_range`).

Verdict: PASS

Reasons: the conclusion, the finite-rank and norm-convergence hypotheses and the completeness of F are the book's; the only difference is the omitted completeness of E, a ruled generalization that I verified by the argument above.
