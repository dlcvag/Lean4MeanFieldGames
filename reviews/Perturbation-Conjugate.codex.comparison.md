# Fidelity comparison: Perturbation-Conjugate

Auditor: codex (OpenAI), 2026-12-08.

## Source premises reconstructed before target inspection

Lecture thm:FR proof Step 3, and Ekeland–Témam III (4.4) p.59, (4.17) p.61: for V(z)=inf_x(f(x)+g(Ax+z)), every q in Y* has V*(q)=g*(q)+f*(−A*q). The lecture invokes Gamma_0, qualification and finite P in the surrounding proof, but the calculation uses only proper f,g and a bounded linear A. Separate suprema by y=Ax+z; no minimax interchange. Neither conjugate is −infinity.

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
| q : StrongDual ℝ F | source |
| z : F, perturbation and conjugate index | source |
| x : E, value-function infimum index | source |

## Comparison and independent checks

Source → note: Ekeland–Témam III (4.4) and (4.17), pp.59,61, give the general-operator calculation; its perturbation sign is reversed, which is accounted for by negating the dual variable. The lecture Step 3 uses exactly Ax+z and −A*q. The note explicitly allows nonconvex f,g, nonattained infima and bottom values of V. The algebra below proves these extensions, with normed spaces permitted by plan.md section 14.

Note → Lean: the infimum is over every x, the conjugate over every z, and q is arbitrary. No extra finite-primal or qualification premise is inserted. The summation order on the right is immaterial. Solution and challenge signatures match.

Proof sketch: q(z)−inf_x cost(x,z)=sup_x(q(z)−cost(x,z)), also if the infimum is bottom or top. Reindex y=Ax+z to obtain sup_(x,y)[−q(Ax)−f(x)+q(y)−g(y)]. Each of these two independent families has a finite member by properness; neither supremum is bottom, so splitting the supremum gives f*(−A*q)+g*(q), including top cases. No exchange of an infimum and supremum, compactness or completeness is invoked.

Nonvacuity and bottom stress test: f=g=0,A=0,q=0 gives zero. With f(t)=−t²,g=0,A=0 on ℝ, V≡bottom; V*≡top, while f*≡top, so the identity remains correct. The note explicitly permits this nonproper V; it does not incorrectly apply a proper-function-only conjugate definition. All inputs are universal and no maximizing witness is asserted.

## Definitions, arithmetic, readability and mechanical checks

I inspected `lean/AnalysisBase/Spec/Convex/Basic.lean`. The project defines predicates/functions, not an additional opaque structure carrying hidden theorem assumptions. `IsProper` expands to the two fields listed in the table whenever used. Body verdict: correct (never bottom and finite somewhere). Carrier verdict: EReal is correct when paired with that predicate. Characterization verdict: equivalent to the source's proper extended-real functions. Representative-independence verdict: no quotient representatives occur. Arbitrary-choice verdict: none.

For the definitions used in this target: conjugate is the actual EReal supremum of finite evaluation minus function value; subdifferential requires finite contact and the global support inequality; infimal convolution is the actual infimum over decompositions, with top dominating an otherwise ambiguous mixed-infinity sum. Body, carrier, characterization, representative independence and absence of arbitrary choice all pass for their occurrences here. For proper inputs and their conjugates the mixed-infinity case cannot arise. `noncomputable` does not replace these extrema by `Classical.choose` witnesses. Real evaluation and real constants are explicitly coerced. In convexity assumptions, `ConvexOn` includes convexity of the domain itself as well as Jensen's inequality, and properness ensures `toReal` is evaluated only at finite values there. It cannot fabricate convexity from its infinity fallback. Standard library continuous-linear maps carry linearity and continuity, precisely the source's continuous dual and bounded operator, not project-specific extra premises.

The conclusion is the named mathematical claim, not a placeholder or a weaker bound substituted for an equality or attainment assertion. Hypotheses have standard mathematical meanings. The uses of the continuous dual never identify it with an L¹ space or assume reflexivity; no unjustified vector-valued target theorem, compact-support convention, L¹ weak compactness, derivative fallback, integral fallback, or division-by-zero is involved. Relevant extended-value and endpoint cases are checked above.

`python3 tools/mfg.py coherence` completed with 1078 notes and 0 problems. No warning was emitted for this statement or for a nullary Prop in its closure. The five emitted task-state warnings concern FGU/GPSM notes, not this audit; the aggregate notice of 426 undocumented upstream declarations does not identify a target-specific disguised assumption. This was a source/statement audit, not a new build or kernel replay. I inspected no other system's comparison and did not run audit/approve/review or any git-writing command.

Form validation: the requested absolute-path `audit-form` command accepted this comparison. Only the eleven requested comparison paths were modified in the worktree.
