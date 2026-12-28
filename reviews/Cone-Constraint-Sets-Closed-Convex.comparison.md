# Fidelity comparison: Cone-Constraint-Sets-Closed-Convex

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises recorded before reading the note statement or Lean

Source read: Ekeland and Témam, *Convex Analysis and Variational Problems* (SIAM 1999), Chapter III, Section 5 ("Important special cases (II)"): ordering relations associated with cones, (5.1)-(5.9), printed pp. 62-63; the primal problem, hypotheses (5.10)-(5.13) and Lemma 5.1 with its proof, printed pp. 63-65 (PDF pp. 77-80; PDF = printed + 15, confirmed on the page headed "191" earlier, and again here by the header "62" on PDF 77).

Premises:

- Standing setting of Section 5 (p. 63): two pairs of locally convex topological vector spaces in duality, V with V*, and Y with Y*. (The chapter's main results are stated for such pairs; Proposition 5.2 later adds "V reflexive Banach".)
- (5.10) A is a non-empty closed convex subset of V and J is a convex lower semicontinuous function of A into R (J plays no role in Lemma 5.1). C is a closed convex cone of Y defining the order p <= q iff q - p in C (5.1) (a "pointed" cone in the book's sense, p. 62, is one with vertex 0 in C); C* = {p* in Y* : <p*,p> >= 0 for all p in C} is its polar cone (5.7), and for a closed convex cone, p in C iff <p*,p> >= 0 for every p* in C* (5.9).
- (5.11) B : A -> Y is convex with respect to the order: B(lambda u + (1 - lambda) v) <= lambda B(u) + (1 - lambda) B(v) for u, v in A and lambda in ]0,1[, i.e. lambda B(u) + (1 - lambda) B(v) - B(lambda u + (1 - lambda) v) in C.
- (5.12) For each p* in C*, u -> <p*, B u> is lower semicontinuous on A.
- (5.13) {u in A : B u <= 0} is non-empty (feasibility; unused in Lemma 5.1).
- (5.20) E_p = {u in V : u in A and B u <= p}, E = {(u,p) in V x Y : u in A, B u <= p}. Lemma 5.1: (i) E_p is closed and convex in V for every p in Y; (ii) E is closed and convex in V x Y. The proof: u in E_p iff <B u - p, p*> <= 0 for all p* in C* ((5.9)), and u -> <Bu - p, p*> is convex lsc on A, so each of these sets is closed convex; the same for (u,p) -> <Bu - p, p*> on A x Y.

## Note Statement and Lean compared with this

The note's Statement: real normed spaces V, Y; A closed convex; K closed pointed convex cone with dual cone K*; B with K-convexity on A and scalarwise lsc against K*; then every slice C_p is closed and convex and so is the joint set C. Lean (`Challenges/AnalysisBase/Convex/ConeConstraints.lean`, `isClosed_convex_coneConstraint_sets`; solution in `lean/AnalysisBase/Convex/ConeConstraints.lean`):

(∀ p, IsClosed {u | u ∈ A ∧ p - B u ∈ K} ∧ Convex ℝ {…}) ∧ IsClosed {w | w.1 ∈ A ∧ w.2 - B w.1 ∈ K} ∧ Convex ℝ {…}

with `p - B u ∈ K` the book's B u <= p (5.1). Definitions opened: Mathlib's `PointedCone ℝ Y` is a submodule over the non-negative reals (a convex cone containing 0), i.e. the book's "pointed cone", with no salient condition K ∩ -K = {0}; `PointedCone.dual p s = {y | ∀ x ∈ s, 0 ≤ p x y}` (Mathlib/Geometry/Convex/Cone/Dual.lean), with `p = (topDualPairing ℝ Y).flip`, `topDualPairing v x = v x`, so the dual is exactly {q in Y* : q(y) >= 0 for y in K}, i.e. (5.7). The Lean conclusion has the same three closed-and-convex assertions as Lemma 5.1 (i), (ii).

Differences from the source: (a) V, Y are normed spaces (the duality pair is Y with its strong dual, V likewise); (b) A is not assumed non-empty, no J, no feasibility (5.13); (c) K-convexity is stated for a, b >= 0 with a + b = 1, including the endpoints, which are trivial (a = 0 gives b B v - B(v) = 0 in K); (d) completeness/reflexivity is not assumed (the book assumes reflexive V only from Proposition 5.2 on; the note's Fidelity section says "the book assumes V and Y reflexive Banach on p. 63", which I could not find on p. 63; the book assumes only the lcs-in-duality setting there. A factual slip in the note's Fidelity section, not in the statement). My sketch that none of these matter: for non-empty A the proof above uses only closedness and convexity of A, convexity of B, lsc of the functionals, and (5.9) (Hahn-Banach for the closed convex cone K in a normed space, K = {y : q y >= 0 for all q in K*}); for empty A all sets are empty, hence closed and convex; completeness is nowhere used.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| V, Y (Type) | typing | Carriers. |
| [NormedAddCommGroup V] [NormedSpace ℝ V] | ruled | plan.md section 14 (functional analysis in normed spaces); specialisation of the book's locally convex space V in duality; no completeness assumed, sketch above. |
| [NormedAddCommGroup Y] [NormedSpace ℝ Y] | ruled | plan.md section 14 (The setting): same as the row above, for Y with its strong dual (the book's duality pair Y, Y*). |
| A : Set V | source | The set A of (5.10). |
| hA_closed : IsClosed A | source | (5.10) closed. |
| hA_conv : Convex ℝ A | source | (5.10) convex. (Non-emptiness of (5.10) is dropped; the statement is true for empty A, see above.) |
| K : PointedCone ℝ Y | source | The cone C defining the order (5.1) (pointed in the book's sense). |
| hK_closed : IsClosed ↑K | source | C closed convex cone (5.10 context, used for (5.9)); convexity is part of PointedCone. |
| B : V → Y | source | The mapping B (5.11); total on V, only its values on A matter (typing). |
| hB_conv | source | (5.11) in the form a B u + b B v - B(a u + b v) in K. Endpoints a or b = 0 are trivial. |
| hB_lsc : ∀ q ∈ K*, LowerSemicontinuousOn (u ↦ q (B u)) A | source | (5.12). |

## Constants and witnesses

Pure statement of closedness and convexity; no constants. The quantifier on p is ∀ p : Y, as in (i); the joint set is a single set. As in the book.

## Traps

- Junk values: none. `q (B u)` is a real continuous linear functional applied to a point; B is total but only its restriction to A is constrained and used. No division, integral, sSup or EReal.
- Vacuity: satisfiable (V = Y = R, A = V, K = [0, infinity), B continuous convex). The conclusion is not trivial: it fails if hB_lsc or closedness of K is dropped (B(1) = 1, B(u) = -1 for u > 1 on A = [1, infinity), K = [0, infinity): {u : B u <= 0} = (1, infinity) is not closed).
- Terminology in the Statement: "closed pointed convex cone" is used in the book's sense (vertex 0 in K); in modern usage "pointed" often means K ∩ -K = {0}, which the Lean does not assume. Minor readability finding: a reader could think the hypothesis is stronger than the Lean's; the note could say "closed convex cone". Not a failure.
- Whether the Statement stands alone: yes; the dual cone K* is defined in the Statement; only LaTeX.
- Mathlib restatement: no.

Verdict: PASS

Reasons: the Lean is Lemma III.5.1 with its hypotheses (5.10)-(5.12) and its conclusion (i)-(ii) in the normed-space setting; the extra generality (A empty allowed, no completeness) is harmless and checked above; every binder is classified.
