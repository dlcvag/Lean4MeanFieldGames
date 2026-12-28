# Fidelity comparison: Conjugate-Translation

Auditor: codex (OpenAI), 2026-12-08.

## Source premises reconstructed before target inspection

Lecture proposition prop:translations: for every proper extended-real H on a real Banach X, a in X, b* and x* in X*, and real c, K(x)=H(x−a)+b*(x)+c has K*(x*)=H*(x*−b*)+(x*−b*)(a)−c. The proof is the bijective change x=z+a. Brezis proof of Theorem 1.11, p.14, explicitly uses the linear-perturbation special case. No convexity is used.

Sources inspected in the main checkout at `literature/`: `books/foundations/Brezis2011.pdf`, `books/foundations/EkelandTemam1999.pdf`, and `notes/ConvexDuality/convex_duality_lecture.tex`. Lecture standing conventions: real Banach spaces, continuous duals, norm topology, proper functions never −infinity and finite somewhere, sup empty = −infinity, inf empty = +infinity. Brezis uses real normed spaces in Chapter 1.

Verdict: PASS — The mathematical target matches its stated scope, with the source comparisons and rulings below.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| universe u | typing |
| E : Type u | typing |
| [NormedAddCommGroup E] | standing |
| [NormedSpace ℝ E] | standing |
| f : E → EReal | source |
| hf : IsProper f | source |
| hf.1: ∀ t, f t ≠ ⊥ | standing |
| hf.2: ∃ t, f t ≠ ⊤ | source |
| a : E | source |
| b : StrongDual ℝ E | source |
| p : StrongDual ℝ E | source |
| c : ℝ | source |
| x : E, conjugate supremum index | source |

## Comparison and independent checks

Source → note: the full formula is explicitly in lecture proposition `prop:translations`. Brezis p.14 verifies its linear-perturbation special case; I did not locate the full translated formula as a separate theorem in either book, so the full citation is to the stated lecture proposition, not an invented book theorem number. The extension from its standing Banach convention to normed spaces is justified by plan.md section 14 and the proof below.

Note → Lean: the note says K is proper, whereas Lean assumes f proper. These are equivalent: translation is a bijection and b(x)+c is finite everywhere. Properness excludes bottom and supplies a finite point in either direction. Signs match: the shift is x−a, slope p−b, and correction +(p−b)(a)−c. Solution and challenge agree.

Proof sketch: substitute x=z+a; the summand becomes (p−b)(z)−f(z)+(p−b)(a)−c. Supremum commutes with adding a real constant. This proof uses no completeness, convexity or lower semicontinuity. It proves the permitted normed-space generalization directly.

Nonvacuity: take f=0, a=b=c=p=0 on ℝ. Both sides vanish. For a sign test take f(t)=t²/2: direct maximization gives (p−b)²/2+(p−b)a−c. All parameters are universally quantified; there are no output witnesses or uniform constants.

## Definitions, arithmetic, readability and mechanical checks

I inspected `lean/AnalysisBase/Spec/Convex/Basic.lean`. The project defines predicates/functions, not an additional opaque structure carrying hidden theorem assumptions. `IsProper` expands to the two fields listed in the table whenever used. Body verdict: correct (never bottom and finite somewhere). Carrier verdict: EReal is correct when paired with that predicate. Characterization verdict: equivalent to the source's proper extended-real functions. Representative-independence verdict: no quotient representatives occur. Arbitrary-choice verdict: none.

For the definitions used in this target: conjugate is the actual EReal supremum of finite evaluation minus function value; subdifferential requires finite contact and the global support inequality; infimal convolution is the actual infimum over decompositions, with top dominating an otherwise ambiguous mixed-infinity sum. Body, carrier, characterization, representative independence and absence of arbitrary choice all pass for their occurrences here. For proper inputs and their conjugates the mixed-infinity case cannot arise. `noncomputable` does not replace these extrema by `Classical.choose` witnesses. Real evaluation and real constants are explicitly coerced. In convexity assumptions, `ConvexOn` includes convexity of the domain itself as well as Jensen's inequality, and properness ensures `toReal` is evaluated only at finite values there. It cannot fabricate convexity from its infinity fallback. Standard library continuous-linear maps carry linearity and continuity, precisely the source's continuous dual and bounded operator, not project-specific extra premises.

The conclusion is the named mathematical claim, not a placeholder or a weaker bound substituted for an equality or attainment assertion. Hypotheses have standard mathematical meanings. The uses of the continuous dual never identify it with an L¹ space or assume reflexivity; no unjustified vector-valued target theorem, compact-support convention, L¹ weak compactness, derivative fallback, integral fallback, or division-by-zero is involved. Relevant extended-value and endpoint cases are checked above.

`python3 tools/mfg.py coherence` completed with 1078 notes and 0 problems. No warning was emitted for this statement or for a nullary Prop in its closure. The five emitted task-state warnings concern FGU/GPSM notes, not this audit; the aggregate notice of 426 undocumented upstream declarations does not identify a target-specific disguised assumption. This was a source/statement audit, not a new build or kernel replay. I inspected no other system's comparison and did not run audit/approve/review or any git-writing command.

Form validation: the requested absolute-path `audit-form` command accepted this comparison. Only the eleven requested comparison paths were modified in the worktree.
