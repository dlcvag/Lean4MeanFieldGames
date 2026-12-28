# Fidelity comparison: Weak-Duality

Auditor: codex (OpenAI), 2026-12-08.

## Source premises reconstructed before target inspection

Lecture prop:weak, §10: proper convex f,g, bounded linear A between real Banach spaces, every primal feasible x and every q in Y* satisfy −f*(−A*q)−g*(q)≤f(x)+g(Ax). Supremum then infimum gives D≤P. The proof adds two Fenchel inequalities; convexity, completeness and feasibility can be dropped for this inequality with proper extended-real functions, since an infeasible cost is +infinity. Ekeland–Témam III p.51 identifies the corresponding inequality with h**(0)≤h(0).

Sources inspected in the main checkout at `literature/`: `books/foundations/Brezis2011.pdf`, `books/foundations/EkelandTemam1999.pdf`, and `notes/ConvexDuality/convex_duality_lecture.tex`. Lecture standing conventions: real Banach spaces, continuous duals, norm topology, proper functions never −infinity and finite somewhere, sup empty = −infinity, inf empty = +infinity. Brezis uses real normed spaces in Chapter 1.

Verdict: PASS — The mathematical target matches its stated scope, with the source comparisons and rulings below.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| universe u | typing |
| E : Type u | typing |
| [NormedAddCommGroup E] | standing |
| [NormedSpace ℝ E] | standing |
| universe v | typing |
| F : Type v | typing |
| [NormedAddCommGroup F] | standing |
| [NormedSpace ℝ F] | standing |
| f : E → EReal | source |
| hf : IsProper f | source |
| hf.1: ∀ t, f t ≠ ⊥ | standing |
| hf.2: ∃ t, f t ≠ ⊤ | source |
| g : F → EReal | source |
| hg : IsProper g | source |
| hg.1: ∀ t, g t ≠ ⊥ | standing |
| hg.2: ∃ t, g t ≠ ⊤ | source |
| A : E →L[ℝ] F (bounded real linear operator) | source |
| x : E, universal primal point | source |
| q : StrongDual ℝ F, universal dual point | source |
| x : E, infimum index | source |
| q : StrongDual ℝ F, supremum index | source |

## Comparison and independent checks

Source → note: the inequality in lecture prop:weak and Ekeland–Témam III (1.6), discussed on p.51, is retained. The note explicitly removes convexity and feasibility. This is a justified strengthening of the source calculation, not a weaker replacement. The normed setting is permitted by plan.md section 14 for reusable functional analysis and the calculation below proves it without completeness.

Note → Lean: the first conjunct compares every x with every q, and the second compares sup_q D(q) to inf_x cost(x). The adjoint is q.comp A and its minus sign is correct. Solution and challenge agree. No bundle supplies the desired inequality as an input.

Proof sketch: at a finite primal point and for finite conjugates, add f*(−A*q)≥−q(Ax)−f(x) and g*(q)≥q(Ax)−g(Ax). If the primal cost is top, the inequality is automatic; if either conjugate is top, D(q)=bottom and it is again automatic. Properness ensures that no conjugate is bottom and no primal summand is bottom. Taking the two extrema proves the second conjunct. This proves the nonconvex, infeasible, incomplete-space extension directly.

Nonvacuity and degeneracy: f=g=0,A=0 has P=D=0, witnessed at q=0. Taking f=δ_{0},g=δ_{1},A=0 gives a legitimately infeasible problem with P=top, still satisfying the claimed inequality. No feasibility, optimizer, reflexivity or uniform constant is asserted.

## Definitions, arithmetic, readability and mechanical checks

I inspected `lean/AnalysisBase/Spec/Convex/Basic.lean`. The project defines predicates/functions, not an additional opaque structure carrying hidden theorem assumptions. `IsProper` expands to the two fields listed in the table whenever used. Body verdict: correct (never bottom and finite somewhere). Carrier verdict: EReal is correct when paired with that predicate. Characterization verdict: equivalent to the source's proper extended-real functions. Representative-independence verdict: no quotient representatives occur. Arbitrary-choice verdict: none.

For the definitions used in this target: conjugate is the actual EReal supremum of finite evaluation minus function value; subdifferential requires finite contact and the global support inequality; infimal convolution is the actual infimum over decompositions, with top dominating an otherwise ambiguous mixed-infinity sum. Body, carrier, characterization, representative independence and absence of arbitrary choice all pass for their occurrences here. For proper inputs and their conjugates the mixed-infinity case cannot arise. `noncomputable` does not replace these extrema by `Classical.choose` witnesses. Real evaluation and real constants are explicitly coerced. In convexity assumptions, `ConvexOn` includes convexity of the domain itself as well as Jensen's inequality, and properness ensures `toReal` is evaluated only at finite values there. It cannot fabricate convexity from its infinity fallback. Standard library continuous-linear maps carry linearity and continuity, precisely the source's continuous dual and bounded operator, not project-specific extra premises.

The conclusion is the named mathematical claim, not a placeholder or a weaker bound substituted for an equality or attainment assertion. Hypotheses have standard mathematical meanings. The uses of the continuous dual never identify it with an L¹ space or assume reflexivity; no unjustified vector-valued target theorem, compact-support convention, L¹ weak compactness, derivative fallback, integral fallback, or division-by-zero is involved. Relevant extended-value and endpoint cases are checked above.

`python3 tools/mfg.py coherence` completed with 1078 notes and 0 problems. No warning was emitted for this statement or for a nullary Prop in its closure. The five emitted task-state warnings concern FGU/GPSM notes, not this audit; the aggregate notice of 426 undocumented upstream declarations does not identify a target-specific disguised assumption. This was a source/statement audit, not a new build or kernel replay. I inspected no other system's comparison and did not run audit/approve/review or any git-writing command.

Form validation: the requested absolute-path `audit-form` command accepted this comparison. Only the eleven requested comparison paths were modified in the worktree.
