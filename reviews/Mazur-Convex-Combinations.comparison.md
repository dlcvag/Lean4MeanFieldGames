# Fidelity comparison: Mazur-Convex-Combinations

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note or the Lean

Source: Brezis (2011), Corollary 3.8 (Mazur), printed p. 61 (PDF p. 76), proved from Theorem 3.7 (a convex set is strongly closed iff weakly closed). Standing setting of Chapter 3: E is a (real) Banach space (n.v.s. with completeness assumed in Chapter 3). Statement: if x_n converges weakly to x (in sigma(E, E')), then there is a sequence (y_n) of convex combinations of the x_n's that converges strongly (in norm) to x. The proof: x lies in the weak closure of C = conv{x_p}, hence in the strong closure of C.

## Binder table (exists_tendsto_convexHull_of_weakly_tendsto)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E, NormedAddCommGroup E, NormedSpace R E | source | Real normed space. |
| CompleteSpace E (dropped) | ruled | plan.md section 14 (The setting), line 1004 (ask only for the structure the argument uses). Proof sketch of the general statement: in a real normed space, if x is a weak limit of u_n then x lies in the weak closure of C = conv{u_k}. By Hahn-Banach strict separation (valid in any normed space), a convex set that is norm-closed equals its weak closure; apply this to the norm closure of C, which is convex and norm-closed, so x lies in the norm closure of C. In a metric space, a point of the closure is a limit of a sequence in C. Completeness is never used. |
| u : N -> E | source | The sequence (x_n). |
| x : E | source | The weak limit. |
| hweak : forall f : StrongDual R E, Tendsto (fun n => f (u n)) atTop (nhds (f x)) | source | Weak convergence in sigma(E, E'). |
| Conclusion: exists y : N -> E, (forall n, y n in convexHull R (range u)) and Tendsto y atTop (nhds x) | source | Sequence of convex combinations of the x_n converging in norm to x. |

## Constants and witnesses

The witness is the sequence (y_n), allowed to depend on (u_n) and x; no constants. Matches. (The book says only "convex combinations of the x_n's"; the Lean puts y_n in the convex hull of the range, which is the same thing: finite convex combinations of the u_k.)

## Traps

- Junk values: none.
- Topology: weak convergence is expressed with all continuous linear functionals (`StrongDual`), correct; norm convergence is `nhds x` in the norm topology. The sequence y is only required to be in the convex hull, not in any norm closure, matching the book.
- Vacuity: u constant = x satisfies the hypotheses; y_n = x works. The statement is not vacuous (conclusion not trivially true: it needs Hahn-Banach).
- Restriction of class: none; Lean is more general than the book (normed rather than Banach), ruled above.
- Extra hypotheses: none.
- Statement stands alone: yes; weak convergence is defined in the Statement, the convex hull is named, strong means norm. All in LaTeX. True as mathematics; no Lean convention.
- restates_mathlib: close but not exactly. The proof is a short chain (weak convergence to `toWeakSpace` convergence, `toWeakSpace_closedConvexHull_eq`, `closedConvexHull_eq_closure_convexHull`, `mem_closure_iff_seq_limit`). The note mentions `toWeakSpace_closedConvexHull_eq`. I suggest `restates_mathlib` naming `toWeakSpace_closedConvexHull_eq`, a judgment for the project, not a FAIL.

Verdict: PASS

Reasons: all three of hypothesis (weak convergence), conclusion (norm-convergent sequence in the convex hull of the range) and scalars agree with Corollary 3.8; the only difference is dropped completeness, which I proved above is not needed.
