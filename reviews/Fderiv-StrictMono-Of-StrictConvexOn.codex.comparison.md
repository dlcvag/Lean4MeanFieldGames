# Fidelity comparison: Fderiv-StrictMono-Of-StrictConvexOn

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Source checked visually in literature/books/foundations/EkelandTemam1999.pdf, printed pp. 23–26 (PDF pp. 38–41), Definition I.5.2 and Propositions I.5.4–5.5. The standing setting is real locally convex spaces in separating duality. For a convex subset A and real-valued F, a Gâteaux differential at u is a continuous linear functional representing every directional derivative at u. For all u,v in A, convexity is equivalent to F(v) ≥ F(u)+F′(u)(v−u); strict convexity is equivalent to the strict inequality whenever u≠v. Convexity is also equivalent to (F′(u)−F′(v))(u−v) ≥ 0 for all u,v in A. The printed (5.20) says V where A is intended, as is clear from the quantified function domain and segment proof. No openness, completeness, finite dimension, or derivative-continuity assumption is stated.

This is an unprinted strict-monotonicity consequence, not Proposition I.5.5 itself: apply the strict tangent inequalities at two distinct points and add them. A Fréchet derivative is sufficient to supply the directional derivatives. Only derivatives at the two selected points are needed. Inner-product and coordinate representations should express exactly the same linear-functional pairing.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E | typing | Underlying carrier. |
| NormedAddCommGroup E | ruled | Explicit normed restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedSpace ℝ E | ruled | Same recorded restriction; plan.md section 7.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| s | ruled | Explicit project-lemma premise; plan.md section 7; proved below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| f | ruled | Explicit project-lemma premise; plan.md section 7; proved below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| hf : StrictConvexOn ℝ s f | ruled | Explicit project-lemma premise; plan.md section 7; proved below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| p | ruled | Explicit project-lemma premise; plan.md section 7; proved below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| q | ruled | Explicit project-lemma premise; plan.md section 7; proved below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| hp : p∈s | ruled | Explicit project-lemma premise; plan.md section 7; proved below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| hq : q∈s | ruled | Explicit project-lemma premise; plan.md section 7; proved below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| hpq : p≠q | ruled | Explicit project-lemma premise; plan.md section 7; proved below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| fp | ruled | Actual Fréchet differential witness; project lemma under plan.md section 7.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| fq | ruled | Actual Fréchet differential witness; project lemma under plan.md section 7.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| hfp | ruled | Actual Fréchet differential witness; project lemma under plan.md section 7.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| hfq | ruled | Actual Fréchet differential witness; project lemma under plan.md section 7.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |

## Comparison and checks

Verdict: PASS

The note identifies this as an unprinted consequence and explicitly states Fréchet, rather than merely Gâteaux, differentiability. Production and challenge agree with its quantifiers, order of subtraction and strict sign. Independent proof: strict convexity yields f(q)>f(p)+fp(q−p) and f(p)>f(q)+fq(p−q). Adding gives (fp−fq)(p−q)>0. For the inner-product version substitute fp(v)=⟨gp,v⟩; no completeness is needed because the representing gradients are supplied. For the coordinate version substitute the finite sum and distribute it to obtain dotProduct. This justifies the general normed/inner-product setting under plan.md section 14. StrictConvexOn already includes convexity of s. No project-defined bundle is used. HasFDerivAt eliminates the default-zero fderiv trap. The function x↦x² on ℝ, p=0, q=1 gives a nonvacuous example; in dimension zero there are no distinct p,q, as expected. No constant, existential choice, integral or denominator occurs. The target is the advertised strict monotonicity, not ordinary monotonicity. Coherence printed no warning or failure for this note.
