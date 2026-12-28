# Fidelity comparison: Kolmogorov-Riesz-Tight

Auditor: codex. Date: 2026-11-23.

## Source premises recorded before Lean

Source checked: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Corollary 4.27 and Theorem 4.26, printed pp. 111--114, with Chapter 4 conventions p. 89, in `literature/books/foundations/Brezis2011.pdf`; bibliography key `brezisFunctionalAnalysisSobolev2010` records year 2011, consistent with the PDF. Before reading the note body, challenge, or implementation, I reconstruct: for every dimension N, every exponent 1 <= p < infinity and every bounded family F in real L^p(R^N), suppose for each epsilon > 0 some delta > 0 works for every f in F and translation h with |h| < delta, giving ||f(.+h)-f||_p < epsilon. Also, for each epsilon > 0 there is a bounded measurable Omega subset R^N with ||f||_{L^p(R^N\Omega)} < epsilon for every f in F. Then F has compact closure in the norm topology of L^p(R^N). The tightness set may depend on epsilon and the fixed family, dimension and exponent, never on individual f. Lebesgue measure, real scalar functions and a.e. identification are standing conventions. The corollary is a sufficient compactness criterion; its converse is mentioned separately in Remark 13.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| Universe of `ι` | typing | The size of the index set has no mathematical effect. |
| `d : ℕ` | standing | Source Euclidean dimension. The zero-dimensional case is the one-point case and bounded subsets of its real Lᵖ space have compact closure. |
| `p : ℝ≥0∞` | source | The exponent. |
| `[Fact (1 ≤ p)]` | source | Exact lower endpoint 1, including p=1. `Fact` merely packages this proposition. |
| `hp_top : p ≠ ⊤` | source | The source expressly assumes p<∞; the project endpoint requirement is considered separately below. |
| `ι : Type*` | typing | Indexing a subset by its own elements recovers the source's arbitrary family F. |
| `f : ι → EuclideanSpace ℝ (Fin d) → ℝ` | source | Representatives of the real Lᵖ family. |
| `hf : ∀ i, MemLp (f i) p volume` | source | Every member belongs to Lᵖ. |
| The universally quantified `i` in `hf` | source | All family members are included. |
| `h_bdd : Bornology.IsBounded (range (fun i => (hf i).toLp (f i)))` | source | Boundedness in the normed Lᵖ quotient, not pointwise boundedness. |
| `h_trans` | source | Uniform Lᵖ translation continuity, equation (22). |
| `ε : ℝ` in `h_trans` | source | Every tolerance is tested. |
| `0 < ε` in `h_trans` | source | Tolerances are strictly positive. |
| `∃ δ : ℝ` in `h_trans` | source | A single scale for the whole family at this tolerance. |
| `0 < δ` in `h_trans` | source | The scale must be positive. |
| `h : EuclideanSpace ℝ (Fin d)` in `h_trans` | source | All translation vectors. |
| `‖h‖ < δ` in `h_trans` | source | The small-translation premise. |
| `i : ι` in `h_trans` | source | The same delta works for every member. |
| `h_tight` | source | Uniform tails outside bounded measurable sets, equation (27). |
| `ε : ℝ` in `h_tight` | source | Every tail tolerance. |
| `0 < ε` in `h_tight` | source | Positive tail tolerance. |
| `∃ Ω : Set (EuclideanSpace ℝ (Fin d))` | source | One tail set for the entire family, allowed to depend on epsilon. |
| `Bornology.IsBounded Ω` | source | The tail set is bounded. |
| `MeasurableSet Ω` | source | The tail set is measurable. |
| `∀ i, eLpNorm (f i) p (volume.restrict Ωᶜ) < ofReal ε` | source | Tail smallness for every member with the same Ω. |
| The universal `i : ι` in `h_tight` | source | No dependence of Ω on an individual member. |

There are no project-defined bundles or definitions in these signatures. The only packed proposition is upstream `Fact (1≤p)`, whose content is explicitly listed. The challenge and production signatures agree, including the order of epsilon, delta, translation and family-member quantifiers.

`MemLp` was inspected in the pinned Mathlib: it means `eLpNorm < ∞`, and the current `eLpNorm` assigns infinity to non-a.e.-strongly-measurable functions. Thus `hf` enforces measurability as well as finite norm. With 1≤p<∞, `p.toReal` is positive and finite; neither the p=0 zero branch nor the p=∞ branch is invoked. `MemLp.toLp` constructs the a.e. class using the given membership proof, without a fallback value. `Bornology.IsBounded` is boundedness for the Lᵖ norm. All these objects have their usual carriers, are invariant under a.e. changes, and impose no hidden choice-dependent property. Euclidean translations preserve Lebesgue null sets, so the translation hypothesis is independent of representatives. Restriction likewise respects a.e. equality.

No unguarded Bochner integral or derivative appears. Nonnegative-integral Lᵖ norms are never zero merely because a function is nonintegrable. The scalar target is R, not an unrestricted vector space. The p=1 conclusion is strong compactness with translation/tail control, not weak sequential compactness derived merely from L¹ boundedness. No dual-of-L-infinity or compact-support-as-interior-support claim occurs.

## Source, note, and Lean

For the finite-exponent statement actually printed, the match is exact. The source's bounded measurable tail set is represented by both predicates, the complement measure is `volume.restrict Ωᶜ`, and the conclusion is norm-compactness of the closure in the full-space Lᵖ quotient. Neither a probability-measure restriction nor bounded domain nor a hidden weak topology has been introduced. Reindexing the source set is harmless. The note and Lean both include p=1.

The tail set Ω may depend on epsilon, d,p and the fixed family, never on individual i. The translation delta has the analogous uniform dependence and is independent of h,i. No universal numerical constant or convergence rate is claimed. The zero family satisfies all assumptions, with Ω empty and any positive delta; finite families of smooth compactly supported functions give nontrivial examples.

## Failure: valid endpoint omitted without the required reason

This is a project-contract failure, not a counterexample to the finite-p theorem. Plan.md section 14, “Endpoints”, requires endpoint exponents whenever the result holds there and permits a different endpoint proof as a separate result until combination. Section 7, “Restricted statements and project lemmas”, expressly says the stepping-stone decision does not waive endpoint omissions without a reason. The note's Fidelity simply asserts an exact finite-p source match; it neither identifies an endpoint result nor gives a reason for excluding infinity. Here the *sufficient* tightness criterion remains true at p=∞, although the usual converse compactness characterization in L∞ does not. Confusing those directions would conceal the omitted endpoint.

Independent endpoint proof: take a uniformly L∞-bounded family with the two stated uniform conditions. For any epsilon choose a nonnegative smooth unit-mass mollifier rho supported in a ball smaller than the common translation delta. Then ||rho*f_i-f_i||∞<epsilon uniformly in i. The smoothed functions are uniformly bounded and uniformly Lipschitz, with constants bounded by the common L∞ bound times ||rho||₁ and ||grad rho||₁. Tightness gives one bounded Ω outside which all f_i have essential supremum less than epsilon; enclose Ω in a ball. Outside the slightly enlarged ball all convolutions also have magnitude at most epsilon. Arzelà–Ascoli on that larger closed ball gives a finite uniform net for the smooth family there; the uniform tails make it a net globally (choose centers from the family, so both center and target have small tails). The uniform mollification error transfers a finite net to the original L∞ family. L∞ completeness then makes its closure compact. This proves the endpoint without assuming that arbitrary L∞ functions are translation-continuous: that continuity is already a hypothesis. The d=0 case is elementary finite-dimensional compactness.

Concrete counterexample to an alleged endpoint obstruction, and a witness excluded by `hp_top`: in dimension 1 set phi(x)=max(1-|x|,0), take p=∞ and f_t=t*phi for t in [0,1]. This family is norm-bounded by 1, obeys ||f_t(.+h)-f_t||∞<=|h| uniformly, and has zero tails outside [-1,1]. Its closure is compact, being the isometric continuous image of [0,1]. Every substantive premise and the conclusion hold, but `p≠∞` rejects it. Together with the proof for arbitrary such families above, this establishes that the missing endpoint is valid rather than merely a special example that happens to work. No mathematical counterexample to the correctly stated finite-p conclusion exists or is claimed.

The remedy belongs in a later change, outside this audit's scope: supply the valid infinity endpoint (possibly separately, as the plan permits) and accurately document coverage. Merely citing Brezis's finite-p corollary does not explain why a true endpoint is absent.

## Mechanical warnings and scope of check

The parent auditor ran `python3 tools/mfg.py coherence` read-only on this checkout. It emitted no warning for this declaration and no nullary-`Prop` warning for its statement closure. Its nonzero result was an unrelated stale generated book; unrelated task/upstream-coverage warnings do not contribute hidden hypotheses here. I inspected the original cited source, note, actual challenge, production signature and relevant upstream definitions. No new build or audit-recording command was run and no other comparison was read.

Verdict: FAIL

The finite-p source, note and Lean agree, but the note omits a valid infinity endpoint without the reason or endpoint result required by plan.md sections 7 and 14. The counterexample to the proposed endpoint obstruction and the general endpoint proof are given above.
