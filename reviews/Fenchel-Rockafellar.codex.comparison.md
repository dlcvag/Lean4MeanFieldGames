# Fidelity comparison: Fenchel-Rockafellar

Auditor: codex (OpenAI), 2026-12-08.

## Source premises reconstructed before target inspection

Ekeland–Témam III Theorem 4.1 p.59, Remark 4.2 pp.60–61, and lecture thm:FR: real Banach X,Y, bounded linear A, f in Gamma_0(X), g in Gamma_0(Y), some x0 in dom f with g finite and norm-continuous at Ax0, and P=inf_x(f(x)+g(Ax))>−infinity. Then P is finite and equals a dual maximum of −f*(−A*q)−g*(q). The maximizing q depends on the full data. No primal minimizer or reflexivity is asserted. Ekeland uses the opposite sign for its dual variable.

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
| [CompleteSpace E] | ruled (plan.md section 7, Restricted statements and project lemmas) |
| [CompleteSpace F] | ruled (plan.md section 7, Restricted statements and project lemmas) |
| f : E → EReal | source |
| hf : IsProper f | source |
| hf.1: ∀ t, f t ≠ ⊥ | standing |
| hf.2: ∃ t, f t ≠ ⊤ | source |
| g : F → EReal | source |
| hg : IsProper g | source |
| hg.1: ∀ t, g t ≠ ⊥ | standing |
| hg.2: ∃ t, g t ≠ ⊤ | source |
| hfc: ConvexOn ℝ (dom f) f.toReal | source |
| hgc: ConvexOn ℝ (dom g) g.toReal | source |
| hfl : LowerSemicontinuous f | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hgl : LowerSemicontinuous g | ruled (plan.md section 7, Restricted statements and project lemmas) |
| A : E →L[ℝ] F (bounded real linear operator) | source |
| hCQ: existence of a qualifying point | source |
| x₀ : E, existential inside hCQ | source |
| f x₀ < ⊤ | source |
| g (A x₀) < ⊤ | source |
| ContinuousAt g (A x₀) in the ambient topology | source |
| hP: ⊥ < inf_x(f x+g(A x)) | source |
| r : ℝ, existential common finite value | source |
| q : StrongDual ℝ F, existential dual maximizer | source |
| conjugate f (−q.comp A) < ⊤ (conclusion) | source |
| conjugate g q < ⊤ (conclusion) | source |
| q′ : StrongDual ℝ F, universal competing dual point | source |
| q′ : StrongDual ℝ F, dual supremum index | source |
| x : E, primal infimum index | source |
| ConvexOn for f: convexity of dom f | source |
| ConvexOn for f: arbitrary u,v in dom f | source |
| ConvexOn for f: real weights a,b with 0≤a, 0≤b, a+b=1 | source |
| ConvexOn for f: Jensen inequality at a•u+b•v | source |
| ConvexOn for g: convexity of dom g | source |
| ConvexOn for g: arbitrary u,v in dom g | source |
| ConvexOn for g: real weights a,b with 0≤a, 0≤b, a+b=1 | source |
| ConvexOn for g: Jensen inequality at a•u+b•v | source |

## Comparison and independent checks

Source → note: Ekeland–Témam III Theorem 4.1 and Remark 4.2, pp.59–61, confirm the cited general operator and continuity qualification. Brezis Theorem 1.12 is the identity-operator case and even discusses P=−infinity. The lecture theorem is the finite-value Gamma_0/Banach formulation. The note now explicitly discloses that it proves less than the books by requiring lower semicontinuity and completeness, and its Statement names those assumptions. The four restricting rows are therefore ruled under plan.md section 7 rather than excess. This does not count as full coverage of the more general book result.

Note → Lean: qualification gives a finite feasible competitor, hP rules out bottom, and the conclusion exhibits an actual real r. It gives one dual q with both conjugates finite, objective r, all other objectives at most r, and supremum exactly r. There is no primal optimizer assertion. The adjoint sign −q.comp A corresponds to Ax+z perturbations; Ekeland's opposite dual sign is a renaming. Solution and challenge match exactly; the proof calling a stronger internal theorem adds no target hypothesis.

Proof sketch: let V(z)=inf_x[f(x)+g(Ax+z)]. Qualification and finite primal value give a global continuous affine support q of V at zero. Fenchel equality gives V*(q)=−V(0). The perturbation identity identifies this with f*(−A*q)+g*(q); neither term is bottom, so both are finite. Negating gives equality of primal and dual values, and weak duality proves maximality and equality with the supremum.

Nonvacuity and dependencies: f=g=0,A=0 on ℝ gives r=0,q=0. With f(t)=exp(t),g=0,A=id, P=0 and q=0 is optimal although the primal minimum is unattained, consistent with the exact conclusion. The real value r is determined by f,g,A; q may depend on the full problem and is uniform over q′. Neither depends on a subsequently chosen competitor. No numerical constants or arbitrary fallback values are present.

## Definitions, arithmetic, readability and mechanical checks

I inspected `lean/AnalysisBase/Spec/Convex/Basic.lean`. The project defines predicates/functions, not an additional opaque structure carrying hidden theorem assumptions. `IsProper` expands to the two fields listed in the table whenever used. Body verdict: correct (never bottom and finite somewhere). Carrier verdict: EReal is correct when paired with that predicate. Characterization verdict: equivalent to the source's proper extended-real functions. Representative-independence verdict: no quotient representatives occur. Arbitrary-choice verdict: none.

For the definitions used in this target: conjugate is the actual EReal supremum of finite evaluation minus function value; subdifferential requires finite contact and the global support inequality; infimal convolution is the actual infimum over decompositions, with top dominating an otherwise ambiguous mixed-infinity sum. Body, carrier, characterization, representative independence and absence of arbitrary choice all pass for their occurrences here. For proper inputs and their conjugates the mixed-infinity case cannot arise. `noncomputable` does not replace these extrema by `Classical.choose` witnesses. Real evaluation and real constants are explicitly coerced. In convexity assumptions, `ConvexOn` includes convexity of the domain itself as well as Jensen's inequality, and properness ensures `toReal` is evaluated only at finite values there. It cannot fabricate convexity from its infinity fallback. Standard library continuous-linear maps carry linearity and continuity, precisely the source's continuous dual and bounded operator, not project-specific extra premises.

The conclusion is the named mathematical claim, not a placeholder or a weaker bound substituted for an equality or attainment assertion. Hypotheses have standard mathematical meanings. The uses of the continuous dual never identify it with an L¹ space or assume reflexivity; no unjustified vector-valued target theorem, compact-support convention, L¹ weak compactness, derivative fallback, integral fallback, or division-by-zero is involved. Relevant extended-value and endpoint cases are checked above.

`python3 tools/mfg.py coherence` completed with 1078 notes and 0 problems. No warning was emitted for this statement or for a nullary Prop in its closure. The five emitted task-state warnings concern FGU/GPSM notes, not this audit; the aggregate notice of 426 undocumented upstream declarations does not identify a target-specific disguised assumption. This was a source/statement audit, not a new build or kernel replay. I inspected no other system's comparison and did not run audit/approve/review or any git-writing command.

Form validation: the requested absolute-path `audit-form` command accepted this comparison. Only the eleven requested comparison paths were modified in the worktree.
