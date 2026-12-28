# Fidelity comparison: Conjugate-Norm

Auditor: codex (OpenAI), 2026-12-08.

## Source premises reconstructed before target inspection

Brezis §1.4 Example 1 p.14; Ekeland–Témam I Proposition 4.2 p.19 with scalar absolute value; lecture proposition prop:norm-conjugates: for every real normed space X and every p in its continuous dual, the conjugate of the norm is 0 when norm p ≤ 1 and +infinity otherwise. The boundary 1 is included; neither reflexivity nor norm attainment is assumed.

Sources inspected in the main checkout at `literature/`: `books/foundations/Brezis2011.pdf`, `books/foundations/EkelandTemam1999.pdf`, and `notes/ConvexDuality/convex_duality_lecture.tex`. Lecture standing conventions: real Banach spaces, continuous duals, norm topology, proper functions never −infinity and finite somewhere, sup empty = −infinity, inf empty = +infinity. Brezis uses real normed spaces in Chapter 1.

Verdict: PASS — The mathematical target matches its stated scope, with the source comparisons and rulings below.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| universe u | typing |
| E : Type u | typing |
| [NormedAddCommGroup E] | standing |
| [NormedSpace ℝ E] | standing |
| p : StrongDual ℝ E | source |
| x : E, conjugate supremum index | source |

## Comparison and independent checks

Source → note: Brezis p.14 gives exactly the closed dual ball formula. The lecture proof also checks it without requiring a norm-attaining vector. The real normed setting is already present in Brezis.

Note → Lean: the condition is `‖p‖ ≤ 1`, not strict inequality, and the other branch is top. The conjugated function is the actual norm coerced into EReal. Solution and challenge agree exactly.

Proof sketch: inside the unit ball p(x)−‖x‖≤0 and x=0 attains zero. Outside it choose v with p(v)>‖v‖ (change sign if needed), and send tv to infinity for t>0. No compactness or reflexivity is needed. This proves the claim also on incomplete normed spaces.

Nonvacuity and endpoints: p=0 always qualifies. On ℝ, p(x)=x has norm 1 and gives zero, whereas p(x)=2x gives top. The zero space has only the first branch and is correctly handled. No witness or constant is chosen in the conclusion.

## Definitions, arithmetic, readability and mechanical checks

I inspected `lean/AnalysisBase/Spec/Convex/Basic.lean`. The project defines predicates/functions, not an additional opaque structure carrying hidden theorem assumptions. `IsProper` expands to the two fields listed in the table whenever used. Body verdict: correct (never bottom and finite somewhere). Carrier verdict: EReal is correct when paired with that predicate. Characterization verdict: equivalent to the source's proper extended-real functions. Representative-independence verdict: no quotient representatives occur. Arbitrary-choice verdict: none.

For the definitions used in this target: conjugate is the actual EReal supremum of finite evaluation minus function value; subdifferential requires finite contact and the global support inequality; infimal convolution is the actual infimum over decompositions, with top dominating an otherwise ambiguous mixed-infinity sum. Body, carrier, characterization, representative independence and absence of arbitrary choice all pass for their occurrences here. For proper inputs and their conjugates the mixed-infinity case cannot arise. `noncomputable` does not replace these extrema by `Classical.choose` witnesses. Real evaluation and real constants are explicitly coerced. In convexity assumptions, `ConvexOn` includes convexity of the domain itself as well as Jensen's inequality, and properness ensures `toReal` is evaluated only at finite values there. It cannot fabricate convexity from its infinity fallback. Standard library continuous-linear maps carry linearity and continuity, precisely the source's continuous dual and bounded operator, not project-specific extra premises.

The conclusion is the named mathematical claim, not a placeholder or a weaker bound substituted for an equality or attainment assertion. Hypotheses have standard mathematical meanings. The uses of the continuous dual never identify it with an L¹ space or assume reflexivity; no unjustified vector-valued target theorem, compact-support convention, L¹ weak compactness, derivative fallback, integral fallback, or division-by-zero is involved. Relevant extended-value and endpoint cases are checked above.

`python3 tools/mfg.py coherence` completed with 1078 notes and 0 problems. No warning was emitted for this statement or for a nullary Prop in its closure. The five emitted task-state warnings concern FGU/GPSM notes, not this audit; the aggregate notice of 426 undocumented upstream declarations does not identify a target-specific disguised assumption. This was a source/statement audit, not a new build or kernel replay. I inspected no other system's comparison and did not run audit/approve/review or any git-writing command.

Form validation: the requested absolute-path `audit-form` command accepted this comparison. Only the eleven requested comparison paths were modified in the worktree.
