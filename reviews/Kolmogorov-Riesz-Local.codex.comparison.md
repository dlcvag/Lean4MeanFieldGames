# Fidelity comparison: Kolmogorov-Riesz-Local

Auditor: codex. Date: 2026-11-23.

## Source premises recorded before Lean

Source checked: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Theorem 4.26, printed pp. 111--113, with Chapter 4 conventions p. 89, in `literature/books/foundations/Brezis2011.pdf`; bibliography key `brezisFunctionalAnalysisSobolev2010` records year 2011, consistent with the PDF. Before reading the note body, challenge, or implementation, I reconstruct: for every dimension N, every exponent 1 <= p < infinity and every bounded family F of real L^p(R^N) functions, assume uniform translation continuity: for every epsilon > 0 there exists delta > 0 such that for every f in F and every h in R^N with |h| < delta, ||f(.+h)-f||_p < epsilon. Then for every measurable Omega subset R^N with finite Lebesgue measure, the restrictions F|Omega have compact closure in L^p(Omega), in the norm topology. Functions are identified a.e.; R^N has its Euclidean norm and Lebesgue measure. Omega need not be bounded or open. Delta may depend on epsilon, F, N and p but not f or h. No uniform numerical bound is asserted in the conclusion.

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
| `Ω : Set (EuclideanSpace ℝ (Fin d))` | source | An arbitrary observation set. |
| `hΩ_meas : MeasurableSet Ω` | source | Exact measurability hypothesis. |
| `hΩ_fin : volume Ω < ⊤` | source | Finite Lebesgue measure; no boundedness or openness is added. |

There are no project-defined bundles or definitions in these signatures. The only packed proposition is upstream `Fact (1≤p)`, whose content is explicitly listed. The challenge and production signatures agree, including the order of epsilon, delta, translation and family-member quantifiers.

`MemLp` was inspected in the pinned Mathlib: it means `eLpNorm < ∞`, and the current `eLpNorm` assigns infinity to non-a.e.-strongly-measurable functions. Thus `hf` enforces measurability as well as finite norm. With 1≤p<∞, `p.toReal` is positive and finite; neither the p=0 zero branch nor the p=∞ branch is invoked. `MemLp.toLp` constructs the a.e. class using the given membership proof, without a fallback value. `Bornology.IsBounded` is boundedness for the Lᵖ norm. All these objects have their usual carriers, are invariant under a.e. changes, and impose no hidden choice-dependent property. Euclidean translations preserve Lebesgue null sets, so the translation hypothesis is independent of representatives. Restriction likewise respects a.e. equality.

No unguarded Bochner integral or derivative appears. Nonnegative-integral Lᵖ norms are never zero merely because a function is nonintegrable. The scalar target is R, not an unrestricted vector space. The p=1 conclusion is strong compactness with translation/tail control, not weak sequential compactness derived merely from L¹ boundedness. No dual-of-L-infinity or compact-support-as-interior-support claim occurs.

## Source, note, and Lean

The source's full finite-exponent local theorem is retained: the observation set may be unbounded, provided it has finite measure, and p=1 is included. Giving a family rather than a set makes no restriction, since any set can be indexed by its elements. In the actual conclusion the range is formed using `((hf i).restrict Ω).toLp (f i)`, so its ambient normed space really is `Lp ℝ p (volume.restrict Ω)`. The shortened generated display hides that measure in proof/type arguments; inspecting the challenge resolves this readability ambiguity. Compactness is of the norm closure, not weak closure or the raw nonclosed family.

The epsilon/delta witnesses may depend on the fixed d,p and the whole family and on epsilon, never on h or i; the conclusion introduces no numerical constants. Finite nets may depend additionally on Ω. The note has exactly these dependencies. Zero families, finite smooth compactly supported families, and Ω=∅ verify satisfiability, including arbitrary/empty index types.

Endpoint check: p=∞ really fails for the source's arbitrary finite-measure Ω. In R choose a smooth compactly supported phi which is 1 on [-1/2,1/2] and zero outside [-1,1], and put f_n(x)=phi(x-3n), n>=1. This family is uniformly L∞ bounded and uniformly translation-continuous. Put Ω=union over n>=1 of (3n-2^(-n-3),3n+2^(-n-3)); Ω is measurable and has finite measure. Each restricted f_n is 1 on its own interval and zero on all the others, so distinct members have L∞(Ω) distance exactly 1. Thus their closure is not compact. The finite-exponent range is mathematically necessary in the cited unrestricted-domain theorem; it is not an arbitrary weakening to evade an endpoint proof.

## Mechanical warnings and scope of check

The parent auditor ran `python3 tools/mfg.py coherence` read-only on this checkout. It emitted no warning for this declaration and no nullary-`Prop` warning for its statement closure. Its nonzero result was an unrelated stale generated book; unrelated task/upstream-coverage warnings do not contribute hidden hypotheses here. I inspected the original cited source, note, actual challenge, production signature and relevant upstream definitions. No new build or audit-recording command was run and no other comparison was read.

Verdict: PASS

The actual normed restriction space and all source quantifiers are preserved. The finite exponent condition is the source's condition and is necessary for arbitrary finite-measure domains, as the endpoint counterexample above verifies.
