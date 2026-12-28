# Fidelity comparison: Isaacs-Example-Abs-Difference

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter3-HJ.tex`, Chapter 3, with bibliography key `tranHamiltonJacobiEquationsTheory2021` (Tran, AMS GSM 213, 2021). The source was read from the main checkout's literature directory because this worktree has no literature directory. All statements use finite-dimensional Euclidean space R^n, the Euclidean norm and inner product.

Section 3.1 Settings fixes T>0, nonempty compact metric control spaces A,B, continuous f:R^n×A×B→R^n and h:R^n×A×B→R, uniformly bounded and uniformly Lipschitz in x, and bounded Lipschitz g:R^n→R. Bounds are uniform over every x,a,b and every pair x,y, with some positive constant depending on the data. Controls on [t,T] are measurable and identified a.e.; strategies are nonanticipating for a.e. agreement on each prefix [t,s). The unique absolutely continuous trajectory solves y'=f(y,a,b), y(t)=x. Payoff is the genuine integral of h plus g(y(T)). V=inf_beta sup_a payoff; U=sup_alpha inf_b payoff. All x and relevant t are quantified, with terminal values supplied by continuity.

The explicit example sets n=2, A=B=[-1,1], f(x,a,b)=(a,b), h=0. For every x and p=(p1,p2), both orders of extrema give |p1|-|p2|. Terminal g is irrelevant to the computation.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| State `x : EuclideanSpace ℝ (Fin 2)` in each identity | source |
| Momentum `p : EuclideanSpace ℝ (Fin 2)` in each identity | source |
| Control `a : Set.Icc (-1) 1` in the dynamics | source |
| Subtype membership `-1 ≤ a ≤ 1` | source |
| Control `b : Set.Icc (-1) 1` in the dynamics | source |
| Subtype membership `-1 ≤ b ≤ 1` | source |
| Ignored state argument of f | source |
| Ignored state argument of h | source |
| Ignored first control argument of h | source |
| Ignored second control argument of h | source |
| Universal `x` in the minimax conclusion | source |
| Universal `p` in the minimax conclusion | source |
| The fixed dimension 2 and Euclidean `WithLp` encoding | typing |

Verdict: PASS — all three targets reproduce the example’s exact two Hamiltonians and minimax equality.

## Source against note; note against Lean

Example 3.7 (`chapter3-HJ.tex:233`) sets n=2, A=B=[-1,1], f=(a,b), h=0. The note has those exact choices. The declarations at `lean/PDEBase/HamiltonJacobi/TerminalViscosity.lean:398`, `:441`, and `:484` match `Challenges/PDEBase/HamiltonJacobi/IsaacsExample.lean`. `WithLp.toLp 2 ![a.1,b.1]` is the Euclidean vector, not the sup-norm coordinate space. The source’s coordinates 1,2 are Lean indices 0,1. Both formulas hold for every x,p, and the last target is the global `IsaacsMinimaxCondition`, not equality at a single point. No data bundle or terminal payoff assumption is present or necessary.

Independent computation: f·p=a p₁+b p₂. Taking the b minimum gives a p₁-|p₂|, whose a maximum is |p₁|-|p₂|. Taking the a maximum first gives |p₁|+b p₂, with the same minimum. Maximize at a=sign(p₁), minimize at b=-sign(p₂), choosing 0 when the coordinate is zero. These witnesses are independent of x; neither requires an opponent’s choice. Equality of the formulas implies minimax for every x,p. There is no conclusion constant with hidden dependence.

## Vacuity, definitions, readability and traps

The interval is nonempty and compact; all affine ranges are bounded by |p₁|+|p₂|, so no conditional-extremum fallback is used. There are no hypotheses to make the result vacuous. For p=(2,3), both sides equal -1; for p=0 they are zero. The resulting Hamiltonian is neither convex nor concave: along (0,s) it is -|s| and along (s,0) it is |s|. This example therefore tests both coordinate signs. There is no selected trajectory, quotient, derivative, integral or division. All structure is explicit and finite-dimensional. It is the actual nonconvex game example, not a weak surrogate. No support, L∞-duality or weak-L1 compactness trap applies; no relevant source misprint is recorded.

## Mechanical check and limits

`mfg.py coherence` completed with 1173 notes, 0 problems, and no mechanical warnings (including no nullary Prop warning for these declarations). It reported 448 upstream declarations lacking notes project-wide, without a statement-specific warning. This is a source/statement audit, not a fresh kernel replay. No other system’s comparison was read. The final comparison is checked with `mfg.py audit-form`.
