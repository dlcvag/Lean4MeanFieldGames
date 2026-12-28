# Fidelity comparison — codex — 2026-11-23

## Source premises reconstructed before inspecting Lean

The citation key `Ekeland` resolves in `bibliography/mfgv10_nn.bib` to Ekeland and Témam, *Convex Analysis and Variational Problems* (SIAM, 1999). I visually inspected the local scanned `literature/books/foundations/EkelandTemam1999.pdf`: printed pages 166, 168–171 and 173–174 are PDF pages 181, 183–186 and 188–189. This source reconstruction was written before opening the note's statement, the production Lean or its challenge; only citation-bearing lines had been extracted to locate the source.

Definition VI.1.1, p.166, takes a real-valued Lagrangian on A×B. A saddle pair (ū,p̄) belongs to A×B and satisfies L(ū,p) ≤ L(ū,p̄) ≤ L(u,p̄) for every u∈A and every p∈B. The initial definition allows arbitrary sets. Before Proposition VI.1.5, p.168 imposes standing hypotheses: V and Z are real reflexive Banach spaces; A⊆V and B⊆Z are nonempty, closed, convex sets; for every u∈A, p↦L(u,p) is concave and upper semicontinuous on B; for every p∈B, u↦L(u,p) is convex and lower semicontinuous on A. L is real-valued, never extended-real. Proposition VI.1.4 identifies the saddle set with A₀×B₀, its coordinate projections. These standing hypotheses must not be inferred from a later Lean signature.

The third assertion of Proposition VI.1.5, p.169, additionally assumes strict convexity of u↦L(u,p) for every p∈B. Its mathematical conclusion is that A₀ has at most one point. The printed sentence says A rather than A₀, but the proof immediately uses two distinct points of A₀ and contradicts strict convexity at their midpoint. Thus this is an identifiable source misprint, not a claim that the admissible set A is a singleton. There is no existence conclusion.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe level u₁ for V | typing | Lean universe bookkeeping. |
| universe level u₂ for Z | typing | Lean universe bookkeeping. |
| V : Type* | ruled | plan.md section 14 permits dropping unused analytic structure; proof below. |
| Z : Type* | ruled | plan.md section 14 permits dropping unused analytic structure; proof below. |
| [AddCommGroup V] | standing | Additive structure of the source real space in the variable where strict curvature is used. |
| [Module ℝ V] | standing | Real scalar structure in that same variable. |
| A : Set V | source | First admissible set. |
| B : Set Z | source | Second admissible set. |
| L : V → Z → ℝ | source | Source real Lagrangian, totalized without restricting feasible values. |
| hstrict : ∀ p∈B, StrictConvexOn ℝ A (L · p) | source | Additional strict curvature assumption of VI.1.5. |
| p : Z in hstrict | source | Quantified point in this occurrence. |
| p∈B in hstrict | source | Membership hypothesis in this occurrence. |
| u : V in the slice lambda of hstrict | typing | Argument of the strictly curved slice. |
| u : V in the projection comprehension | source | Quantified point in this occurrence. |
| u∈A in the projection comprehension | source | Membership hypothesis in this occurrence. |
| p : Z in the existential companion in the projection | source | Quantified point in this occurrence. |
| p∈B in the existential companion in the projection | source | Membership hypothesis in this occurrence. |
| x : V in the projection-defining saddle predicate | source | Quantified point in this occurrence. |
| x∈A in the projection-defining saddle predicate | source | Membership hypothesis in this occurrence. |
| y : Z in the projection-defining saddle predicate | source | Quantified point in this occurrence. |
| y∈B in the projection-defining saddle predicate | source | Membership hypothesis in this occurrence. |
| u₁ : V in the Subsingleton conclusion | source | Quantified point in this occurrence. |
| u₁∈A₀ in the Subsingleton conclusion | source | Membership hypothesis in this occurrence. |
| u₂ : V in the Subsingleton conclusion | source | Quantified point in this occurrence. |
| u₂∈A₀ in the Subsingleton conclusion | source | Membership hypothesis in this occurrence. |
| Convex ℝ A within StrictConvexOn | standing | Convexity of the carrier in the upstream strict-curvature predicate. |
| x : V in the strict-curvature inequality within StrictConvexOn | source | Quantified point in this occurrence. |
| x∈A in the strict-curvature inequality within StrictConvexOn | source | Membership hypothesis in this occurrence. |
| y : V in the strict-curvature inequality within StrictConvexOn | source | Quantified point in this occurrence. |
| y∈A in the strict-curvature inequality within StrictConvexOn | source | Membership hypothesis in this occurrence. |
| x≠y in the strict-curvature inequality within StrictConvexOn | source | Strict curvature compares distinct feasible points. |
| a : ℝ in the strict-curvature inequality within StrictConvexOn | source | First coefficient. |
| b : ℝ in the strict-curvature inequality within StrictConvexOn | source | Second coefficient. |
| 0<a in the strict-curvature inequality within StrictConvexOn | source | Strict positivity of the first coefficient. |
| 0<b in the strict-curvature inequality within StrictConvexOn | source | Strict positivity of the second coefficient. |
| a+b=1 in the strict-curvature inequality within StrictConvexOn | source | Normalization of the coefficients. |

## Source against note; note against Lean

The note explicitly weakens the unused Chapter VI assumptions, retaining a real vector space only in the strictly curved variable and allowing the other coordinate to be an arbitrary type. The target `subsingleton_saddlePointFst_of_strictConvexOn` in `lean/AnalysisBase/Convex/SaddlePoints.lean` and `Challenges/AnalysisBase/Convex/SaddlePoints.lean` has exactly that scope and states the set-theoretic `Subsingleton` conclusion for A₀. Its membership formula matches the note, including both feasibility conditions. The source's printed A instead of A₀ is corrected openly in the note, and its proof confirms the correction. For a direct check, A=B=ℝ and L(u,p)=u²−p² satisfies the source assumptions with A nonsingleton but A₀={0}; hence the literal printed A claim is false, whereas the formal corrected claim is true. There is currently no Ekeland file under `paper_registry/misprints/`; the note records the reading but the required centralized erratum has not been recorded. That documentation omission is reported here without changing the mathematical fidelity verdict or editing another file.

Independent proof for the plan.md section 14 generalization: Suppose two first coordinates u₁≠u₂ occur in saddle pairs with p₁,p₂. The cross inequalities imply (u₂,p₁) is also a saddle pair and L(u₁,p₁)=L(u₂,p₁)=α. The midpoint lies in A by the convex carrier in `StrictConvexOn`. Strict convexity gives its value at p₁ strictly below α, contradicting minimality of u₁. No property of Z, no concavity, no topology, and no existence theorem enters.

Witness dependence: witnesses of opposite coordinates may depend on the two candidate projection points. There is no chosen saddle, no existential conclusion, and no numerical constant. `Set.Subsingleton` means every pair of members is equal; it also holds for the empty set, as does the source's “at most one.” If the opposite admissible set is empty, the strict-curvature premise can be vacuous but the projection is then empty too, so this is a correct boundary case rather than a hidden existence premise. A=B=ℝ and L(u,p)=u²−p² gives a nonvacuous test with unique pair (0,0). L(u,p)=exp(u)−exp(−p) has both strict curvatures and no saddle, confirming that upgrading at-most-one to existence would be wrong. No integral, derivative, infimum, division, or arbitrary-choice default appears.

## Definitions, traps, and mechanical checks

`IsSaddlePointOn` is the upstream predicate in `Mathlib/Order/SaddlePoint.lean`: for every x∈A and y∈B, L(ū,y)≤L(x,p̄). It does not itself assert feasibility. Every saddle pair in this statement is separately required to belong to A×B, so substitution of x=ū and y=p̄ recovers exactly the source's two inequalities. Body: correct. Carrier: real-valued functions on the stated spaces. Representative independence: no quotient or representative occurs. Characterization: equivalent, not merely sufficient. Arbitrary choice: none in the predicate. There is no project-defined structure or bundle in this signature, so there are no concealed project fields to classify. `ConvexOn` and `ConcaveOn` include convexity of their carrier and the usual affine-combination inequalities; strict variants also require unequal points and strictly positive coefficients. These upstream predicates introduce no fixed proposition as a hypothesis.

The read-only `python3 tools/mfg.py coherence` run for this batch produced no statement-specific warning and no zero-argument `Prop` warning for this theorem. Its exit status was 1 because the built book edition is out of date; separate warnings concerned the unrelated GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters tasks, and it reported 331 upstream declarations without notes. No build, audit-recording command, ledger write, or other system's comparison was used for this assessment.

The compact-support-on-restricted-domains, scalar L∞ duality, vector-valued Lp target, and L¹ weak-subsequence traps are inapplicable to this real-valued convex-optimization statement. The result is a full stated implication/equivalence, not a proof-internal lemma substituted for the source's conclusion.

Verdict: PASS — The stated uniqueness property, its quantifiers and its explicitly generalized setting faithfully express the corrected source assertion.
