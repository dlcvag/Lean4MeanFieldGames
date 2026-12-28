# Fidelity comparison: Biconjugate-Epigraph-Closed-Convex-Hull

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises recorded before reading the note statement or Lean

Source read: Ekeland and Témam, *Convex Analysis and Variational Problems* (SIAM 1999), Chapter I: Definition 2.1 and Definition 2.2 (convex functions with values in the extended reals; epigraph epi F = {(u,a) in V x R : F(u) <= a}), printed pp. 7-8; Definition 3.2 (Gamma-regularization G of F: the pointwise supremum of the continuous affine functions below F) and Proposition 3.2, printed pp. 15-16; Definition 4.1 (polar F*), Proposition 4.1 (the bipolar F** is the Gamma-regularization) and Section 4.2, printed pp. 16-18 (PDF pp. 22-23, 30-33; PDF = printed + 15, confirmed on the page headed "5" being PDF 20).

Premises: V is a real locally convex Hausdorff space (the chapter's standing setting; in duality with V* by the natural pairing, for normed V the topological dual, as stated in Section 4.3); F is any map V to extended reals R-bar = [-infinity, +infinity] (no convexity or properness). Hypothesis of Proposition 3.2: there is a continuous affine function everywhere below F. Conclusion: epi G = closed convex hull (closure of the convex hull) of epi F. By Proposition 4.1, G = F**, where F*(u*) = sup_u {<u,u*> - F(u)} and F**(u) = sup_{u* in V*} {<u,u*> - F*(u*)}, with the usual conventions (F* is -infinity when F is identically +infinity, F is allowed to take -infinity). Closure is in the topology of V x R.

## Note Statement and Lean compared with this

Note Statement: E real normed space, F : E -> R-bar with a continuous affine minorant p(x) - c <= F(x), p in E*, c real; then {(x,t) : F**(J_E x) <= t} = closure of co {(x,t) : F(x) <= t}. This is Propositions 3.2 and 4.1 combined, specialised to a normed space (the book's own Section 4.3 treats V normed with V* its dual, and in a normed space the closure of a convex set is the same in the weak and norm topologies by Hahn-Banach, Corollary 1.4 on p. 5, so the norm-closure statement is what the book's weak-topology statement says there). Lean (`Challenges/AnalysisBase/Convex/EkelandTemamComplements.lean`, `real_epigraph_biconjugate_eq_closure_convexHull`; solution in `lean/AnalysisBase/Convex/EkelandTemamComplements.lean`) agrees with the note.

Definitions opened (`lean/AnalysisBase/Spec/Convex/Basic.lean`): `conjugate f p = ⨆ x, (p x : EReal) - f x`, p in the continuous dual. This is (4.2) with the pairing; terms with f x = ⊤ give ⊥ (EReal real minus top), terms with f x = ⊥ give ⊤, and a supremum over only ⊥ terms is ⊥, matching the book's conventions (F* = -infinity when F = +infinity everywhere). `conjugate (conjugate F)` is a function on the dual of E*; evaluated at the canonical image `inclusionInDoubleDual ℝ E x` it equals the sup over phi in E* of phi x minus F*(phi), which is (4.10). The epigraph in the Lean uses real second coordinate (q.2 : ℝ) and `F q.1 ≤ ↑q.2`, as in (2.7).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E (Type) | typing | Carrier. |
| [NormedAddCommGroup E] [NormedSpace ℝ E] | ruled | plan.md section 14 (functional analysis: normed spaces, as the argument requires). A specialisation of the book's locally convex Hausdorff space to the normed case, which the book itself uses for duality (Section 4.3); not a generalisation, so a true source theorem stays true. |
| F : E → EReal | source | F : V to R-bar, arbitrary, as in Proposition 3.2. |
| ha : ∃ p c, ∀ x, ↑(p x − c) ≤ F x | source | Hypothesis of Proposition 3.2: a continuous affine function everywhere below F (p in StrongDual, so p x - c is continuous affine). It excludes the case F = -infinity somewhere in the regularisation. |

## Constants and witnesses

The conclusion is a set equality in E x R. There is no constant and no witness; p and c in the hypothesis play no role in the conclusion. As in the book.

## Traps

- Junk values: none arise. EReal arithmetic is real-minus-extended, which is total and agrees with the book: (r : EReal) - ⊤ = ⊥, (r : EReal) - ⊥ = ⊤. The case F = ⊤ everywhere: F* = ⊥ everywhere, F** = ⊤ everywhere (sup over phi of phi x - ⊥ = ⊤), both sides empty; I checked this against the book's convention. F taking the value ⊥ somewhere is excluded by `ha` (⊥ < any real).
- Vacuity: `ha` is satisfiable and not trivial (F = ‖.‖, F = ⊤, indicator functions of convex sets with affine minorant); E x R sets are genuine. The conclusion is not trivially true: for non-convex F both sides are strictly bigger than epi F.
- Closure convention: closure is in the product topology of E x R with the norm of E (Lean's `closure` on E × ℝ); the book's weak closed convex hull equals this by Hahn-Banach. Good.
- Whether the Statement stands alone: yes, apart from the wikilink to Fenchel-Conjugate; "co" with an overline is closed convex hull; only LaTeX. The notation F** ∘ J_E is explained. The Statement should say the minorant is "continuous affine" (it does, in coordinates p(x) - c).
- Mathlib restatement: no. I did not find a Mathlib statement of this form (Mathlib's Fenchel-Moreau development, where present, is for other function types and does not give the epigraph/closed-convex-hull identity); the solution module proves it by its own argument (the note's Proof idea), not by one or two Mathlib lemmas.

Verdict: PASS

Reasons: the Lean says Proposition 3.2 combined with Proposition 4.1 in a normed space; every binder is the book's hypothesis or the normed-space setting the project and the book use; the edge cases of the extended-real arithmetic are right.
