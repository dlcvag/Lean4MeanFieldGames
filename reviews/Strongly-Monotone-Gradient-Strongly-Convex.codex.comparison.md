# Fidelity comparison: Strongly-Monotone-Gradient-Strongly-Convex

## Premises and quantifiers

All four requested notes have empty `sources` lists and explicitly identify themselves as project lemmas with no printed source. Thus there is no cited passage in `literature/` to reconstruct or verify. The applicable authorization is `plan.md` section 7, “Restricted statements and project lemmas”; an independent proof sketch is required instead.

For every real normed space G, real-valued differentiable f, derivative field D and real c, if (D(x)-D(y))(x-y) is at least c times the squared norm of x-y for every x,y, then for every a,b>=0 with a+b=1 the value at ax+by plus (c/2)ab times that squared norm is at most af(x)+bf(y). A gradient version uses a real Hilbert space. No positivity of c is stipulated; the conclusion uses the explicitly stated modulus convention.

Reading-order disclosure: I initially opened the notes to locate their sources; that output also exposed their generated Lean signatures. This premise reconstruction precedes opening the implementation or challenge, but is not a fully blind reconstruction preceding all exposure to Lean. No other auditor’s comparison was read.

## Binder and hypothesis inventory

Substantive rows use the project-lemma ruling, not a fictitious printed source.

| Binder or hypothesis | Classification |
|---|---|
| Universe level of G (derivative variant) | typing |
| G : Type | ruled (plan.md section 7, project-lemma ruling) |
| NormedAddCommGroup G | ruled (plan.md section 7, project-lemma ruling) |
| NormedSpace ℝ G | ruled (plan.md section 7, project-lemma ruling) |
| f : G → ℝ | ruled (plan.md section 7, project-lemma ruling) |
| D : G → StrongDual ℝ G | ruled (plan.md section 7, project-lemma ruling) |
| c : ℝ (derivative variant) | ruled (plan.md section 7, project-lemma ruling) |
| hD : ∀ z, HasFDerivAt f (D z) z | ruled (plan.md section 7, project-lemma ruling) |
| z : G quantified in hD | ruled (plan.md section 7, project-lemma ruling) |
| hmono : ∀ z₁ z₂, c * norm(z₁-z₂)^2 ≤ (D z₁-D z₂)(z₁-z₂) | ruled (plan.md section 7, project-lemma ruling) |
| z₁ : G quantified in hmono | ruled (plan.md section 7, project-lemma ruling) |
| z₂ : G quantified in hmono | ruled (plan.md section 7, project-lemma ruling) |
| Universe level of E (gradient variant) | typing |
| E : Type | ruled (plan.md section 7, project-lemma ruling) |
| NormedAddCommGroup E | ruled (plan.md section 7, project-lemma ruling) |
| InnerProductSpace ℝ E | ruled (plan.md section 7, project-lemma ruling) |
| CompleteSpace E (the stated Hilbert-space setting) | ruled (plan.md section 7, project-lemma ruling) |
| f : E → ℝ | ruled (plan.md section 7, project-lemma ruling) |
| gf : E → E | ruled (plan.md section 7, project-lemma ruling) |
| c : ℝ (gradient variant) | ruled (plan.md section 7, project-lemma ruling) |
| hgrad : ∀ z, HasGradientAt f (gf z) z | ruled (plan.md section 7, project-lemma ruling) |
| z : E quantified in hgrad | ruled (plan.md section 7, project-lemma ruling) |
| hmono : ∀ z₁ z₂, c * norm(z₁-z₂)^2 ≤ inner(gf z₁-gf z₂,z₁-z₂) | ruled (plan.md section 7, project-lemma ruling) |
| z₁ : E quantified in gradient hmono | ruled (plan.md section 7, project-lemma ruling) |
| z₂ : E quantified in gradient hmono | ruled (plan.md section 7, project-lemma ruling) |
| x : G or E quantified in the unfolded conclusion | ruled (plan.md section 7, project-lemma ruling) |
| x ∈ Set.univ (tautological membership) | typing |
| y : G or E quantified in the unfolded conclusion | ruled (plan.md section 7, project-lemma ruling) |
| y ∈ Set.univ (tautological membership) | typing |
| a : ℝ quantified in the conclusion | ruled (plan.md section 7, project-lemma ruling) |
| b : ℝ quantified in the conclusion | ruled (plan.md section 7, project-lemma ruling) |
| 0 ≤ a in the conclusion | ruled (plan.md section 7, project-lemma ruling) |
| 0 ≤ b in the conclusion | ruled (plan.md section 7, project-lemma ruling) |
| a + b = 1 in the conclusion | ruled (plan.md section 7, project-lemma ruling) |

## Comparison and independent proof sketch

Verdict: PASS

The note explicitly declares a project lemma, with no printed source to compare. Its derivative version agrees with `lean/AnalysisBase/Convex/GradientQuadraticBounds.lean:186` and `Challenges/AnalysisBase/Convex/GradientQuadraticBounds.lean:57`; its Hilbert-space gradient version agrees with implementation line 256 and challenge line 107 in those files. The normed-space pairing in the prose is dual evaluation, not an assumed inner product on G. The gradient version explicitly requires a real Hilbert space, consistent with `CompleteSpace E` in Lean. The whole space is the domain, and c is universally quantified over all real numbers.

Independent proof: let d=y-x and define h(t)=f(x+td)-f(x)-t D(x)(d)-(c/2)t²||d||². For t>0, applying monotonicity at x+td and x and dividing by t gives (D(x+td)-D(x))(d)>=ct||d||², so h'(t)>=0. Differentiability ensures continuity on [0,1]; the one-dimensional mean value theorem gives h(1)>=h(0)=0. No continuity of the derivative field and no integration theorem is needed. Thus f(y)>=f(x)+D(x)(y-x)+(c/2)||y-x||².

For a,b>=0 with a+b=1 set z=ax+by. Apply the tangent bound at z to x and y, multiply by a and b, and add. The linear terms cancel. Since x-z=b(x-y) and y-z=-a(x-y), the quadratic terms total (c/2)(ab²+ba²)||x-y||²=(c/2)ab||x-y||². This is the displayed Jensen inequality, including a=0 or b=0. None of these steps requires c>=0 or an inner product on G. In the Hilbert case set D(z)(v)=<gf(z),v>; the derivative and monotonicity assumptions become precisely those above. This justifies the abstract setting and the identified gradient/convexity use under `plan.md` section 14.

## Definitions, traps and nonvacuity

`StrongConvexOn` in `.lake/packages/mathlib/Mathlib/Analysis/Convex/Strong.lean:117` unfolds to `UniformConvexOn` with modulus r ↦ c/2*r². The latter, at line 40, says the domain is convex and quantifies over both points and all nonnegative weights summing to one. On `Set.univ`, point memberships and domain convexity impose no restriction. Moving the modulus term to the left yields exactly the note's displayed inequality. In particular the factor is c/2, not c, and there is no implicit positivity requirement on c. Ordinary terminology reserves “strong” convexity for positive c, but this note explicitly states the Mathlib convention and discusses zero and negative c. No Hilbert identity for the squared norm is used in the normed-space proof.

`HasFDerivAt` at `.lake/packages/mathlib/Mathlib/Analysis/Calculus/FDeriv/Defs.lean:123` asserts a genuine derivative with the specified continuous linear map; `StrongDual ℝ G` is the continuous real dual, not an identification with an L1 space. `HasGradientAt` in `.lake/packages/mathlib/Mathlib/Analysis/Calculus/Gradient/Basic.lean:68` expresses this same derivative via inner-product duality. The statement supplies the field gf explicitly instead of evaluating a default-zero gradient. These predicates have the intended carriers and bodies and do not select junk derivatives. Derivatives are unique; there is no dependence on representatives or arbitrary choice. No project-defined structure fields are hidden in either theorem.

For every real c, E=R and f(t)=(c/2)t², D(t)(v)=ctv, gf(t)=ct satisfy monotonicity with equality and the conclusion with equality. This tests positive c, zero c and negative c and detects a missing factor of two. Constant functions with c=0 provide another witness in every admissible space. The zero-dimensional case is valid as well. There are no integrability issues or divisions by potentially zero parameters: the proof divides only by t>0 and the statement only by 2. The conclusion uses exactly the given c with no changed modulus or existential constant; all pairs and weights are universally quantified. Both variants state the full advertised strong-convexity conclusion, not just a tangent helper lemma.

## Mechanical checks and scope

`mfg.py coherence` completed with exit 1 and two repository-wide problems: the built book edition and `docs/ledger.csv` are out of date. It also reported an aggregate backlog of 376 upstream declarations without notes. It printed no statement-specific warning for this note, and no nullary-Prop warning. This is not a clean repository coherence pass; neither generated artifact was rewritten. The inspected target statements use Mathlib definitions directly and introduce no project-defined structure, bundled hypothesis or hidden fixed proposition.

The compact-support/restricted-measure trap, identification of the dual of L-infinity with L1, and weak compactness from mere L1 boundedness do not occur. The scalar field is real; all relevant domain and target structures are explicit. This is a fidelity review and proof-sketch check, not a new build or kernel replay. No other comparison or seeded fixture was read. Only the requested comparison files were written. The four comparisons were checked together using `mfg.py audit-form`.
