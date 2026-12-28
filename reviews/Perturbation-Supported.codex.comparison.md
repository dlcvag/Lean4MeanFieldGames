# Fidelity comparison: Perturbation-Supported

Auditor: codex (OpenAI), 2026-12-08.

## Source premises reconstructed before target inspection

Lecture thm:FR proof Steps 1–2; Ekeland–Témam III Proposition 2.3 proof p.53: under proper convex f,g, bounded linear A, ambient continuity qualification and finite primal infimum, V(z)=inf_x(f(x)+g(Ax+z)) is proper and convex and has a continuous subgradient at zero. Continuity of a finite competitor bounds V above near zero; convexity and finite V(0) exclude −infinity anywhere. The support functional depends on f,g,A. Global lower semicontinuity of V is not asserted.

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
| hfc: ConvexOn ℝ (dom f) f.toReal | source |
| hgc: ConvexOn ℝ (dom g) g.toReal | source |
| A : E →L[ℝ] F (bounded real linear operator) | source |
| hCQ: existence of a qualifying point | source |
| x₀ : E, existential inside hCQ | source |
| f x₀ < ⊤ | source |
| g (A x₀) < ⊤ | source |
| ContinuousAt g (A x₀) in the ambient topology | source |
| hP: ⊥ < inf_x(f x+g(A x)) | source |
| z : F, parameter of V | source |
| x : E, infimum index defining V | source |
| V: let-bound value function, not an independent input | typing |
| IsProper V: ∀ z, V z ≠ ⊥ (conclusion) | source |
| IsProper V: ∃ z, V z ≠ ⊤ (conclusion) | source |
| p : StrongDual ℝ F, existential support at zero | source |
| V 0 ≠ ⊥ and V 0 ≠ ⊤, subdifferential contact requirements | source |
| w : F and V 0+p(w−0) ≤ V w for every w | source |
| ConvexOn for f: convexity of dom f | source |
| ConvexOn for f: arbitrary u,v in dom f | source |
| ConvexOn for f: real weights a,b with 0≤a, 0≤b, a+b=1 | source |
| ConvexOn for f: Jensen inequality at a•u+b•v | source |
| ConvexOn for g: convexity of dom g | source |
| ConvexOn for g: arbitrary u,v in dom g | source |
| ConvexOn for g: real weights a,b with 0≤a, 0≤b, a+b=1 | source |
| ConvexOn for g: Jensen inequality at a•u+b•v | source |

## Comparison and independent checks

Source → note: the result is exactly the intermediate mathematical content of lecture Steps 1–2 and Ekeland–Témam III Proposition 2.3's proof, p.53. Lower semicontinuity of V is not a premise or a conclusion. Proper convex f,g and continuity qualification suffice. The normed-space setting follows the locally bounded convex proof below and is allowed by plan.md section 14; no Baire argument is needed once a local upper bound is available.

Note → Lean: hP excludes bottom but alone would permit top; hCQ supplies a finite competitor, hence V(0) is real. The conclusion separately asserts properness, convexity of the real finite values, and nonempty continuous subdifferential at zero. Thus finite contact is part of the conclusion, not hidden as an assumption. Solution and challenge match. The wording “No global lower semicontinuous” is a grammatical blemish, not a mathematical ambiguity.

Independent proof sketch: continuity at Ax₀ bounds the competitor f(x₀)+g(Ax₀+z) on a ball about zero. If V(z₁)=−infinity, combine arbitrarily negative finite competitors at z₁ with the finite competitor at z₂=−θz₁/(1−θ), for small θ>0; convexity then forces V(0)=−infinity, contradiction. Hence V never takes bottom and is finite at zero. Approximate infimizers and convex combinations prove its convexity without attainment. Local upper boundedness gives local Lipschitz continuity at zero; its finite continuous sublinear directional derivative has a continuous linear minorant by Hahn–Banach, which supports V globally. Completeness and global lower semicontinuity are unused.

Nonvacuity and dependencies: f=g=0,A=0 on ℝ yields V=0 and support p=0. The existence of a support may depend on the full f,g,A data; it is a single functional controlling every w, as in the source. No uniform constants or primal minimizing point are claimed.

## Definitions, arithmetic, readability and mechanical checks

I inspected `lean/AnalysisBase/Spec/Convex/Basic.lean`. The project defines predicates/functions, not an additional opaque structure carrying hidden theorem assumptions. `IsProper` expands to the two fields listed in the table whenever used. Body verdict: correct (never bottom and finite somewhere). Carrier verdict: EReal is correct when paired with that predicate. Characterization verdict: equivalent to the source's proper extended-real functions. Representative-independence verdict: no quotient representatives occur. Arbitrary-choice verdict: none.

For the definitions used in this target: conjugate is the actual EReal supremum of finite evaluation minus function value; subdifferential requires finite contact and the global support inequality; infimal convolution is the actual infimum over decompositions, with top dominating an otherwise ambiguous mixed-infinity sum. Body, carrier, characterization, representative independence and absence of arbitrary choice all pass for their occurrences here. For proper inputs and their conjugates the mixed-infinity case cannot arise. `noncomputable` does not replace these extrema by `Classical.choose` witnesses. Real evaluation and real constants are explicitly coerced. In convexity assumptions, `ConvexOn` includes convexity of the domain itself as well as Jensen's inequality, and properness ensures `toReal` is evaluated only at finite values there. It cannot fabricate convexity from its infinity fallback. Standard library continuous-linear maps carry linearity and continuity, precisely the source's continuous dual and bounded operator, not project-specific extra premises.

The conclusion is the named mathematical claim, not a placeholder or a weaker bound substituted for an equality or attainment assertion. Hypotheses have standard mathematical meanings. The uses of the continuous dual never identify it with an L¹ space or assume reflexivity; no unjustified vector-valued target theorem, compact-support convention, L¹ weak compactness, derivative fallback, integral fallback, or division-by-zero is involved. Relevant extended-value and endpoint cases are checked above.

`python3 tools/mfg.py coherence` completed with 1078 notes and 0 problems. No warning was emitted for this statement or for a nullary Prop in its closure. The five emitted task-state warnings concern FGU/GPSM notes, not this audit; the aggregate notice of 426 undocumented upstream declarations does not identify a target-specific disguised assumption. This was a source/statement audit, not a new build or kernel replay. I inspected no other system's comparison and did not run audit/approve/review or any git-writing command.

Form validation: the requested absolute-path `audit-form` command accepted this comparison. Only the eleven requested comparison paths were modified in the worktree.
