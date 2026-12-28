# Fidelity comparison: Gateaux-Strict-Convex-Iff-Strict-Tangent-Lower-Bound

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Source checked visually in literature/books/foundations/EkelandTemam1999.pdf, printed pp. 23–26 (PDF pp. 38–41), Definition I.5.2 and Propositions I.5.4–5.5. The standing setting is real locally convex spaces in separating duality. For a convex subset A and real-valued F, a Gâteaux differential at u is a continuous linear functional representing every directional derivative at u. For all u,v in A, convexity is equivalent to F(v) ≥ F(u)+F′(u)(v−u); strict convexity is equivalent to the strict inequality whenever u≠v. Convexity is also equivalent to (F′(u)−F′(v))(u−v) ≥ 0 for all u,v in A. The printed (5.20) says V where A is intended, as is clear from the quantified function domain and segment proof. No openness, completeness, finite dimension, or derivative-continuity assumption is stated.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E | typing | Underlying carrier. |
| NormedAddCommGroup E | ruled | Explicit normed restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedSpace ℝ E | ruled | Same recorded restriction; plan.md section 7.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| C | source | Convex subset in I.5.4–5.5. |
| hC | source | Convexity of that subset. |
| F | source | Real-valued function, represented on the ambient space. |
| F' | source | Continuous linear Gâteaux differentials. |
| hderiv | source | Directional derivatives at every x∈C in every direction v. |
| x, membership x∈C in hderiv | source | Universal domain of differentiability. |
| v in hderiv | source | All directions, not only unit vectors. |
| u in the conclusion | source | Arbitrary point of C. |
| u∈C | source | Domain of the tangent/monotonicity comparison. |
| v in the conclusion | source | Arbitrary second point of C. |
| v∈C | source | Domain of comparison. |
| u≠v in the conclusion | source | Required for the strict inequality (5.15). |

## Comparison and checks

Verdict: PASS

Production and challenge signatures agree. The Statement names the normed setting, and Fidelity explicitly distinguishes it from the source’s locally convex setting, meeting plan.md section 7. No project-defined bundle occurs. The predicates use actual derivative witnesses, not a default-zero derivative. No numerical constants or existential witnesses occur. Empty or singleton convex sets give the expected vacuous equivalences, but the assertion is substantive for C=ℝ and F(x)=x². No Lp endpoint, density/support, integral, or dual-representation trap is involved. Coherence printed no warning or failure for this note.

Forward: compare the endpoint secant slope with a strictly smaller intermediate secant slope, which bounds the derivative. Reverse: the two tangent inequalities at an interior convex combination are strict for distinct endpoints; weight and add. The source defines right directional derivatives for every v; applying that definition also to −v gives the left derivative with the same linear differential, so the two-sided HasDerivAt convention adds no regularity. The ambient extension is explicit in the Statement, and values outside C do not enter the conclusion.
