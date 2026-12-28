# Fidelity audit: Lp-Uniformly-Convex

Auditor: codex (OpenAI); 2026-11-27. Independent comparison; no other auditor comparison consulted.

## Source premises recorded before reading Lean

Source inspected: `literature/books/foundations/Brezis2011.pdf`. The bibliography key `brezisFunctionalAnalysisSobolev2010` identifies the 2011 book (ISBN 978-0-387-70914-7); the key suffix is not the publication year. Chapter 4, pp. 89–90, fixes a sigma-finite measure space, real scalar functions, and identification modulo equality almost everywhere.

Theorem 4.10 Step 2 and Remark 3, pp. 96–97: for every 1 < p < infinity, Lp is uniformly convex. Every epsilon > 0 admits delta > 0 uniform over all unit-ball pairs f,g with distance at least epsilon, bounding midpoint norm by 1-delta. First Clarkson inequality covers p≥2; second covers 1<p≤2 with conjugate exponent q. Scalar functions are real; arbitrary Banach-valued functions are not covered. Both endpoints generally fail.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| α : Type* | standing | Underlying measure space |
| MeasurableSpace α | standing | Sigma-algebra |
| μ : Measure α | ruled | plan.md section 14 permits general measures; measure-independent Clarkson proof below |
| p : ℝ≥0∞ | source | Lp exponent |
| [Fact (1 ≤ p)] / Fact.out | typing | Normed-space instance; follows from the strict lower bound or p≥2 |
| hp : 1 < p | source | Full range in Step 2 and Remark 3 |
| hp_top : p ≠ ∞ | source | Finite exponent |
| UniformConvexSpace.uniform_convex | source | Conclusion field, not an assumed property |
| ε : ℝ in uniform_convex | source | Every separation tolerance |
| 0 < ε | source | Positive separation |
| ∃ δ : ℝ | source | Modulus chosen before both functions |
| 0 < δ | source | Strict positive deficit |
| F : Lp ℝ p μ | source | Every first unit vector |
| ‖F‖ = 1 | source | Unit-sphere form, equivalent to the unit-ball form |
| G : Lp ℝ p μ | source | Every second unit vector |
| ‖G‖ = 1 | source | Second unit-vector condition |
| ε ≤ ‖F-G‖ | source | Uniform separation condition |
| ‖F+G‖ ≤ 2-δ | source | Uniform convexity conclusion; halve the deficit for midpoint form |

## Source → note → Lean

Verdict: PASS

The source's Step 2 plus Remark 3 gives the claimed exponent range. The note explicitly discloses general measures and real scalars, and the generalization is permitted by plan.md section 14 for Lp estimates. The target at `lean/AnalysisBase/Lp/ClarksonSecond.lean:619` and its challenge have the same mathematical content. The Statement uses unit balls and midpoint norm, whereas the upstream `UniformConvexSpace.uniform_convex` field uses unit spheres and the sum norm. These are equivalent for real normed spaces. I inspected Mathlib's `exists_forall_closed_ball_dist_add_le_two_sub`, which derives the ball form by normalizing vectors whose norms are close to one and using a triangle estimate for the remaining vectors. Multiplying by 1/2 converts sum deficit to midpoint deficit. Thus there is no loss of the quantified unit-ball assertion.

## Independent generalization proof and dependence

For p≥2, first Clarkson gives ||(f+g)/2||p^p + ||(f-g)/2||p^p ≤1 on the unit ball. For 1<p≤2, second Clarkson gives ||(f+g)/2||p^q + ||(f-g)/2||p^q ≤1, with q=p/(p-1). Put e=min(epsilon,1)>0 and r=p or q as appropriate. Then δ=1-(1-(e/2)^r)^(1/r)>0 bounds the midpoint deficit. The scalar inequalities integrate for any measure; all powers of the Lp functions are integrable, and p-1>0 prevents a conjugate-exponent singularity. This proves the full general-measure statement independently of sigma-finiteness.

The Lean proposition permits δ to depend on the fixed space, measure and p as well as epsilon, exactly as the qualitative source property does; it does not expose the stronger measure-independent explicit modulus. Crucially it quantifies δ before F and G. The proof above shows an even more uniform choice exists. The p≥2 result is an explicitly named part of the full theory, with the 1<p<2 omission explained in Fidelity and covered by the separate theorem, rather than a weakened surrogate for the full statement.

## Definition and boundary checks

`UniformConvexSpace` has one field, which was unfolded in the table. Body: PASS (positive deficit uniform over separated pairs). Carrier: PASS (real normed Lp, not a pseudonormed space with unintended zero-distance classes). Representative independence: PASS (Lp is quotiented by a.e. equality and the norm is invariant). Characterization: PASS (sphere and ball forms agree in this real vector space). Choice dependence: PASS (existential modulus, no `Classical.choose` fallback in the proposition). No project-defined structure or nullary analytic assumption is present.

The one-point probability space at p=2 supplies a nontrivial instance. Zero measure gives the zero vector space, where an empty unit sphere makes the definition trivially true, correctly so; it does not make the theorem vacuous on nonzero spaces. If epsilon>2, no unit-ball pair can satisfy the separation premise, which is the usual harmless boundary case. All Lp norms are finite, so the real norm is not the zero image of infinity. No derivative or Bochner-integral junk value occurs in the statement. The target stays real-valued and does not make the false claim for arbitrary Banach-valued Lp.

The endpoint infinity fails on a two-piece probability space: let f be 1 on both pieces and g be 1 on the first and -1 on the second. Both norms are one, their distance is two, and their midpoint has norm one. At p=1, two disjoint indicators normalized to have norm one give the same distance-two/midpoint-one obstruction. The finite-exponent exclusion is therefore substantive. The cited Step 2 is on printed p. 96 and Remark 3 on p. 97; the note's endpoint reference to “Remark 6, p. 95” is a locator error (Remark 6 occurs in the later L1 discussion), but the displayed counterexample is correct and sufficient independently.

## Mechanical and scope checks

`python3 tools/mfg.py coherence` completed with no warning for this statement and no nullary-Prop warning in its closure. Its three task warnings concern unrelated paper results; its sole failure is the stale built book edition. No regeneration or new Lean compilation was performed. The production signature agrees with the named challenge. No other auditor comparison or seeded-test expectation was read.

