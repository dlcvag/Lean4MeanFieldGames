# Fidelity comparison: Pointwise-Limit-Of-Continuous-Linear-Maps

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note or the Lean

Source: Brezis (2011), Corollary 2.3, printed p. 33 (PDF p. 48), a consequence of the uniform boundedness principle (Theorem 2.2). Hypotheses: E and F Banach spaces; (T_n) a sequence of continuous linear operators E -> F such that for every x in E the sequence T_n x converges, with limit denoted Tx. Conclusions: (a) sup_n ||T_n||_{L(E,F)} < infinity; (b) T in L(E,F); (c) ||T||_{L(E,F)} <= liminf_n ||T_n||. Proof in the book: (a) is Theorem 2.2 (needs E Banach, F normed); then ||Tx|| <= c||x|| at the limit and T is clearly linear; (c) from ||T_n x|| <= ||T_n|| ||x||.

## Binder table (exists_continuousLinearMap_of_tendsto_pointwise)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E, NormedAddCommGroup E, NormedSpace R E, CompleteSpace E | source | E Banach (real); completeness is used (Baire). |
| F, NormedAddCommGroup F, NormedSpace R F | source | Real normed space F. |
| CompleteSpace F (dropped) | ruled | plan.md section 14 (The setting), line 1004 (only the structure the argument uses). Proof sketch: for each x, (T_n x) converges, hence is bounded; Banach-Steinhaus (needs only E complete, F normed) gives sup ||T_n|| < infinity. T_0 is additive and homogeneous as a pointwise limit of linear maps (uniqueness of limits in F, which is Hausdorff). From ||T_n x|| <= C||x|| we get ||T_0 x|| <= C||x||, so T_0 is continuous. Finally ||T_n x|| <= ||T_n|| ||x|| for all n; take liminf, using lim ||T_n x|| = ||T_0 x|| (continuity of the norm) to get ||T_0 x|| <= (liminf ||T_n||)||x||. The completeness of F is never used. |
| T : N -> E ->L[R] F | source | The sequence (T_n) in L(E,F). |
| T0 : E -> F | source | The pointwise limit (Brezis's "T", introduced as a name for the limit). |
| hT : forall x, Tendsto (fun n => T n x) atTop (nhds (T0 x)) | source | T_n x -> Tx for every x. |
| Conclusion 1: Bornology.IsBounded (range T) | source | (a), norm-boundedness of the set {T_n} in L(E,F). |
| Conclusion 2: exists T' : E ->L[R] F, (forall x, T' x = T0 x) | source | (b): the limit is a continuous linear map. |
| Conclusion 3: ‖T'‖ <= liminf (fun n => ‖T n‖) atTop | source | (c). |

## Constants and witnesses

T' is a witness (equal to T_0 as a function); no other constants; matches (b) and (c).

## Traps

- Junk values: `Filter.liminf` over R is a junk-prone value when the sequence is unbounded. Here the sequence ||T_n|| is nonnegative and, by the first conjunct, bounded above, so liminf is the genuine limit inferior. The Lean uses the real liminf in the same statement as the boundedness, and the Statement as printed (bullets 1 and 2) is true as mathematics: after bullet 1, the liminf in bullet 2 is a finite real number. No counterexample.
- Vacuity: T_n = 0 satisfies everything; T_n = n-th partial sum operators etc. are nontrivial examples. Not vacuous.
- Restriction of class: none (the Lean class is larger: F need not be complete).
- Extra hypotheses: none.
- Statement stands alone: yes. L(E,F), the limit T_0 and the norm are defined or standard. All in LaTeX.
- restates_mathlib: no; the proof uses `banach_steinhaus` but also constructs the limit operator and bounds its norm: not one or two lemmas. Mathlib has `continuousLinearMapOfTendsto` for the construction, but the statement combines this with the liminf bound.

Verdict: PASS

Reasons: the three conclusions are exactly (a), (b), (c) of Corollary 2.3 with the same hypotheses, except that the codomain need not be complete (a ruled generalization, proved above).
