# Fidelity comparison: Projected-Gradient-Minimizing-Sequence

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Source inspected: Ekeland–Temam VII.2, printed pp.201,203–205, especially Lemmas 2.3–2.4. The source works on the affine divergence constraint for a specific convex integral functional J in the minimal-surface dual problem. Its derivative is bounded and Lipschitz, with Hessian bound c₁; iterates use a Poisson correction, equivalently an orthogonal projection onto the affine feasible set. Lemma 2.3 gives descent with coefficient c₁/2−1/ρₙ. Lemma 2.4 prints 0<c₂≤ρₙ≤c₃<∞ and concludes that every generated feasible sequence maximizes the dual objective. The proof uses a strictly negative descent coefficient, which requires c₁c₃<2, absent from the printed statement. Quantifiers: fixed source data and arbitrary feasible initial point and step sequence satisfying the intended bounds; conclusion concerns objective convergence, not iterate convergence or existence of an optimizer. General closed convex constraints, bounded-below functionals, and a general Hilbert space are an abstraction requiring an independent argument. This reconstruction precedes opening the note and Lean.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| H | ruled | plan.md section 14: abstract Hilbert-space generalization of the source model; independent proof below. |
| C | ruled | plan.md section 14: abstract Hilbert-space generalization of the source model; independent proof below. |
| J | ruled | plan.md section 14: abstract Hilbert-space generalization of the source model; independent proof below. |
| J' | ruled | plan.md section 14: abstract Hilbert-space generalization of the source model; independent proof below. |
| J'' | ruled | plan.md section 14: abstract Hilbert-space generalization of the source model; independent proof below. |
| NormedAddCommGroup H | standing | Normed additive carrier. Source uses a real L² Hilbert space. |
| InnerProductSpace ℝ H | standing | Real inner product. Source uses a real L² Hilbert space. |
| CompleteSpace H | standing | Hilbert completeness. Source uses a real L² Hilbert space. |
| hC | source | Convexity of the source affine constraint. |
| hJ_conv | source | Convexity of J. |
| hbdd | source | Source J is bounded below (indeed nonnegative); explicit here to keep the real infimum genuine. |
| c₁ | source | Uniform second derivative bound. |
| hJ' | source | Directional derivative of J represented by J'. |
| hJ'' | source | Directional derivative of J' represented by J''. |
| hc₁ | source | Operator norm bound on the second derivative. |
| u | source | Arbitrary feasible generated sequence. |
| ρ | source | Step sequence. |
| c₂ | source | Positive uniform lower step bound. |
| c₃ | source | Finite uniform upper step bound. |
| hc₂ | source | Strict positivity of c₂. |
| hρ | source | Both step inequalities for every n. |
| hu | source | Every iterate belongs to C. |
| hc₃ | ruled | plan.md section 7, Restricted statements, owner decision 22 November 2026: the note explicitly discloses the stronger condition c₁c₃<2 and says the printed source is not a special case. It also explains the source correction, recorded in misprints/EkelandTemam1999.md row 3 and finding ET-VII-2-56-STEP. The restriction is not passed off as printed text. |
| hproj | ruled | plan.md section 14: actual metric projection onto general convex C replaces the affine projection; independent proof below. |
| x in hJ',hJ'',hc₁ | source | Every base point of C. |
| x∈C | source | Derivative assumptions apply throughout C. |
| v | source | Every H-valued direction, not only feasible directions. |
| n | source | Every natural iterate index. |
| w : C | source | Every feasible competitor in the projection infimum. |
| t in directional derivatives | typing | Real line parameter, differentiated at zero. |

## Comparison and checks

Verdict: PASS

Source against note: the Notes section clearly describes an abstraction, identifies the source's specific functional and affine set, and explicitly says the printed lemma is not a special case because its step restriction is insufficient. The correction is visible in the summary and Statement. The source's bounded first derivative is not assumed here, and the proof below establishes that it is unnecessary. The additional bounded-below condition holds automatically for the source's positive square-root integral. General convex C need not be closed because the theorem assumes an attained projection at every actual step, rather than asserting existence of projections. The actual production and challenge signatures agree with the note, including c₁c₃<2 rather than division by c₁.

Independent section 14 proof: write L=c₁, rₙ=ρₙ and dₙ=uₙ₊₁−uₙ. The derivative bound on each segment in C implies a Lipschitz gradient on C and the Taylor upper bound with quadratic coefficient L/2; directional derivatives suffice by the one-dimensional mean-value inequality. The attained projection gives ⟨uₙ−rₙJ′(uₙ)−uₙ₊₁,w−uₙ₊₁⟩≤0 for every w∈C. Taking w=uₙ gives J(uₙ₊₁)+δ‖dₙ‖²≤J(uₙ), where δ=1/c₃−L/2>0. The objectives decrease to a finite limit and ∑‖dₙ‖²<∞. Combining the same projection inequality for an arbitrary w with convexity and the Taylor bound gives

2rₙ(J(uₙ₊₁)−J(w)) ≤ ‖uₙ−w‖²−‖uₙ₊₁−w‖²+(rₙL−1)‖dₙ‖².

The last coefficient is uniformly bounded above. Sum this inequality. If the objective limit exceeded J(w), the left side would grow at least linearly because rₙ≥c₂>0, while the right side is bounded above by the initial squared distance plus the summable step error. Contradiction. The limit therefore equals inf_C J. This proof uses no minimizer, weak compactness, globally bounded gradient, or closedness of C.

Source fault checked independently: in the book's model Ω=(0,1)², a=1, f=0, constant p⁰=(1,0) and ρₙ=2√2 are feasible. The normalized gradient J′(−pⁿ)=−pⁿ/√2 has zero divergence, the Poisson correction is zero, and the recurrence flips pⁿ. The dual value stays −√2 while p=0 gives supremum −1. Thus the printed lemma really is false in its own model, not just in an abstract quadratic example. This is a counterexample to the source omission, not to the corrected audited theorem.

Vacuity/junk checks: hu 0 supplies C≠∅ and nonempty J-image; hbdd makes sInf a genuine real infimum. Norm distances are nonnegative and the projected iterate is an attained candidate, so the distance infimum is also genuine. hc₁ at u₀ implies c₁≥0; the step inequalities imply c₃>0. The product condition admits c₁=0 without a zero-denominator convention. HasDerivAt supplies actual derivatives. A quadratic on H=ℝ with a small constant positive step and C=ℝ supplies nonconstant admissible iterates. No project-defined hypothesis structure appears. All constants are hypotheses fixed for the complete sequence; the conclusion promises objective convergence only, with no uniform rate, minimizer, or iterate convergence.

Mechanical check: mfg.py coherence reported no warning or failure for this target. No build or audit record was run.
