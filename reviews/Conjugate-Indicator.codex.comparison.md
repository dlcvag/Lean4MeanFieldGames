# Fidelity comparison: Conjugate-Indicator

Auditor: codex (OpenAI), 2026-12-08.

## Source premises reconstructed before target inspection

Brezis §1.4 Example 2, printed p.14; Ekeland–Témam I §4.3 p.19; lecture §9, Indicators: for every nonempty subset C of a real normed space and every continuous linear p, the conjugate of the 0/+infinity indicator is sup over C of p. No convexity or closedness is assumed for this identity. Process exception: the initial note read exposed its generated Lean signature before this reconstruction; this audit cannot claim strict premises-first independence for this one item.

Sources inspected in the main checkout at `literature/`: `books/foundations/Brezis2011.pdf`, `books/foundations/EkelandTemam1999.pdf`, and `notes/ConvexDuality/convex_duality_lecture.tex`. Lecture standing conventions: real Banach spaces, continuous duals, norm topology, proper functions never −infinity and finite somewhere, sup empty = −infinity, inf empty = +infinity. Brezis uses real normed spaces in Chapter 1.

Verdict: PASS — The mathematical target matches its stated scope, with the source comparisons and rulings below.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| universe u | typing |
| E : Type u | typing |
| [NormedAddCommGroup E] | standing |
| [NormedSpace ℝ E] | standing |
| C : Set E | source |
| hC : C.Nonempty | source |
| p : StrongDual ℝ E | source |
| x : E and membership x ∈ C, supremum indices | source |

## Comparison and independent checks

Source → note: the nonempty-set identity is exactly Brezis Example 2 and Ekeland–Témam I §4.3. “Convex indicator” here names the 0/+infinity construction, not an assumption that C is convex; the note explicitly says convexity/closedness are unnecessary.

Note → Lean: `Cᶜ.indicator (fun _ => ⊤)` is zero on C and top off C, not the 1/0 characteristic function. The nested supremum over x and its membership proof is precisely the support function. The solution and challenge have identical target signatures.

Proof sketch: outside C each summand is finite minus top, hence bottom; inside C it is p(x). Removing bottom summands leaves the supremum over C. This works in any real normed space and even for the empty set; retaining nonemptiness follows the printed source.

Witnesses and nonvacuity: C={0}, p=0 gives both sides zero, on E=ℝ or the zero space. There are no existential constants. For unbounded C the supremum can be top and the equality still has its intended meaning.

## Definitions, arithmetic, readability and mechanical checks

I inspected `lean/AnalysisBase/Spec/Convex/Basic.lean`. The project defines predicates/functions, not an additional opaque structure carrying hidden theorem assumptions. `IsProper` expands to the two fields listed in the table whenever used. Body verdict: correct (never bottom and finite somewhere). Carrier verdict: EReal is correct when paired with that predicate. Characterization verdict: equivalent to the source's proper extended-real functions. Representative-independence verdict: no quotient representatives occur. Arbitrary-choice verdict: none.

For the definitions used in this target: conjugate is the actual EReal supremum of finite evaluation minus function value; subdifferential requires finite contact and the global support inequality; infimal convolution is the actual infimum over decompositions, with top dominating an otherwise ambiguous mixed-infinity sum. Body, carrier, characterization, representative independence and absence of arbitrary choice all pass for their occurrences here. For proper inputs and their conjugates the mixed-infinity case cannot arise. `noncomputable` does not replace these extrema by `Classical.choose` witnesses. Real evaluation and real constants are explicitly coerced. In convexity assumptions, `ConvexOn` includes convexity of the domain itself as well as Jensen's inequality, and properness ensures `toReal` is evaluated only at finite values there. It cannot fabricate convexity from its infinity fallback. Standard library continuous-linear maps carry linearity and continuity, precisely the source's continuous dual and bounded operator, not project-specific extra premises.

The conclusion is the named mathematical claim, not a placeholder or a weaker bound substituted for an equality or attainment assertion. Hypotheses have standard mathematical meanings. The uses of the continuous dual never identify it with an L¹ space or assume reflexivity; no unjustified vector-valued target theorem, compact-support convention, L¹ weak compactness, derivative fallback, integral fallback, or division-by-zero is involved. Relevant extended-value and endpoint cases are checked above.

`python3 tools/mfg.py coherence` completed with 1078 notes and 0 problems. No warning was emitted for this statement or for a nullary Prop in its closure. The five emitted task-state warnings concern FGU/GPSM notes, not this audit; the aggregate notice of 426 undocumented upstream declarations does not identify a target-specific disguised assumption. This was a source/statement audit, not a new build or kernel replay. I inspected no other system's comparison and did not run audit/approve/review or any git-writing command.

Form validation: the requested absolute-path `audit-form` command accepted this comparison. Only the eleven requested comparison paths were modified in the worktree.
