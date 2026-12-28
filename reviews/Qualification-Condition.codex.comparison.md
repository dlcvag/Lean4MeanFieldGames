# Fidelity comparison: Qualification-Condition

Auditor: codex (OpenAI), 2026-12-08.

## Source premises reconstructed before target inspection

Lecture immediately after thm:FR: for Gamma_0 g on real Banach Y, the existence of x0 in dom f such that g is finite and ambient-continuous at Ax0 is equivalent to A(dom f) meeting interior(dom g). Interior continuity of a lower semicontinuous convex function uses completeness. Relative continuity on dom g is insufficient; the singleton indicator on a nonzero space demonstrates why.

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
| [CompleteSpace F] | standing |
| f : E → EReal | source |
| hf : IsProper f | source |
| hf.1: ∀ t, f t ≠ ⊥ | standing |
| hf.2: ∃ t, f t ≠ ⊤ | source |
| g : F → EReal | source |
| hg : IsProper g | source |
| hg.1: ∀ t, g t ≠ ⊥ | standing |
| hg.2: ∃ t, g t ≠ ⊤ | source |
| hgconv: ConvexOn ℝ (dom g) g.toReal | source |
| hgl : LowerSemicontinuous g | source |
| A : E →L[ℝ] F (bounded real linear operator) | source |
| x : E, existential qualification witness on the left | source |
| f x < ⊤, left-hand domain condition | source |
| g (A x) < ⊤, left-hand finite-value condition | source |
| ContinuousAt g (A x), left-hand ambient continuity | source |
| x : E, existential witness on the right | source |
| f x < ⊤, right-hand domain condition | source |
| A x ∈ interior (dom g), right-hand condition | source |
| y : F, effective-domain comprehension variable | typing |
| ConvexOn for g: convexity of dom g | source |
| ConvexOn for g: arbitrary u,v in dom g | source |
| ConvexOn for g: real weights a,b with 0≤a, 0≤b, a+b=1 | source |
| ConvexOn for g: Jensen inequality at a•u+b•v | source |

## Comparison and independent checks

Source → note: the equivalence is explicitly stated just after the lecture Fenchel–Rockafellar theorem. Ekeland–Témam III (4.21), p.61, verifies the finite ambient-continuity version of the qualification. Banach completeness is required only of F for the interior continuity argument; E is just used to index possible points Ax. The normed generalization in E is allowed by plan.md section 14 and is justified by that observation and the pointwise proof below.

Note → Lean: Gamma_0 g is expanded into properness, convexity on its domain and lower semicontinuity; completeness is on F, not on a mistakenly swapped space. The intersection A(dom f)∩interior(dom g) is encoded by an existential preimage x, which is equivalent. The left uses ContinuousAt, not ContinuousWithinAt on dom g. Solution and challenge match.

Proof sketch: continuity with finite value makes the inverse image of a sufficiently large finite upper interval a neighborhood on which g<top; hence Ax lies in interior(dom g). Conversely, on the open convex interior, g is finite. Its closed sublevel sets cover this Baire space because F is Banach. Baire yields a local upper bound somewhere, convexity propagates continuity to every interior point, and the finite real function agrees with the extended-real one on a neighborhood of Ax. The same x works in both directions, so no extra witness dependence occurs.

Nonvacuity and trap: g=0 and f=0 makes both sides true. For g=δ_{0} on ℝ and A=0, both sides are false even though g restricted to its domain is constant and continuous. This confirms that relative continuity cannot slip through. Properness makes all uses of g.toReal on dom g genuine real values; no bottom or top fallback supplies the proof.

## Definitions, arithmetic, readability and mechanical checks

I inspected `lean/AnalysisBase/Spec/Convex/Basic.lean`. The project defines predicates/functions, not an additional opaque structure carrying hidden theorem assumptions. `IsProper` expands to the two fields listed in the table whenever used. Body verdict: correct (never bottom and finite somewhere). Carrier verdict: EReal is correct when paired with that predicate. Characterization verdict: equivalent to the source's proper extended-real functions. Representative-independence verdict: no quotient representatives occur. Arbitrary-choice verdict: none.

For the definitions used in this target: conjugate is the actual EReal supremum of finite evaluation minus function value; subdifferential requires finite contact and the global support inequality; infimal convolution is the actual infimum over decompositions, with top dominating an otherwise ambiguous mixed-infinity sum. Body, carrier, characterization, representative independence and absence of arbitrary choice all pass for their occurrences here. For proper inputs and their conjugates the mixed-infinity case cannot arise. `noncomputable` does not replace these extrema by `Classical.choose` witnesses. Real evaluation and real constants are explicitly coerced. In convexity assumptions, `ConvexOn` includes convexity of the domain itself as well as Jensen's inequality, and properness ensures `toReal` is evaluated only at finite values there. It cannot fabricate convexity from its infinity fallback. Standard library continuous-linear maps carry linearity and continuity, precisely the source's continuous dual and bounded operator, not project-specific extra premises.

The conclusion is the named mathematical claim, not a placeholder or a weaker bound substituted for an equality or attainment assertion. Hypotheses have standard mathematical meanings. The uses of the continuous dual never identify it with an L¹ space or assume reflexivity; no unjustified vector-valued target theorem, compact-support convention, L¹ weak compactness, derivative fallback, integral fallback, or division-by-zero is involved. Relevant extended-value and endpoint cases are checked above.

`python3 tools/mfg.py coherence` completed with 1078 notes and 0 problems. No warning was emitted for this statement or for a nullary Prop in its closure. The five emitted task-state warnings concern FGU/GPSM notes, not this audit; the aggregate notice of 426 undocumented upstream declarations does not identify a target-specific disguised assumption. This was a source/statement audit, not a new build or kernel replay. I inspected no other system's comparison and did not run audit/approve/review or any git-writing command.

Form validation: the requested absolute-path `audit-form` command accepted this comparison. Only the eleven requested comparison paths were modified in the worktree.
