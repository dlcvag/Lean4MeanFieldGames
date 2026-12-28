# Audit of Schaefer-Fixed-Point-Convex (claude)

## Premises from the source (Evans, PDE, 2nd ed., Sec. 9.2.2, paragraph "A fixed point theorem for convex sets", printed p. 540; checked in the PDF)
X real Banach space; K a convex subset of X with 0 in K; A : K -> K continuous and compact (bounded sets map to precompact sets); the set {u in K : u = lambda A[u] for some 0 <= lambda <= 1} bounded. Then A has a fixed point in K. The source says "the proof is a slight modification" and does not assume K closed.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| X real Banach (NormedAddCommGroup, NormedSpace R, CompleteSpace) | source | |
| K : Set X, hK_convex, hK_zero : 0 in K | source | |
| hK_closed : IsClosed K | standing | not printed, but the printed statement is false without it. Counterexample I verified: X = R, K = [0,1), A(u) = (u+1)/2; A maps K to K, is continuous, compact, the homotopy set {u = t(u+1)/2} = [0,1) is bounded, and the only fixed point is 1, not in K. Closedness is the minimal repair and is disclosed in the Fidelity. (The misprints list for Evans2010 does not yet have a row for this omission; this is a records gap, not a fidelity defect.) |
| A : X -> X, hA_cont : ContinuousOn A K, hA_maps : MapsTo A K K | typing | ambient extension of A : K -> K, equivalent |
| hA_compact : forall bounded s ⊆ K, IsCompact (closure (A '' s)) | source | "compact mapping" |
| h_bdd : IsBounded {u in K such that exists t in [0,1], u = t • A u} | source | |

## Note against source
Conclusion exists u in K with A u = u: same. Proof check (my own sketch): pick M above the bound; r_M radial truncation is continuous and K stays invariant (0 in K, convex); K' = closed convex hull of r_M(A(K ∩ closedBall 0 M)) is compact (Mazur: the hull of a precompact set in a Banach space is precompact, and closed), convex, inside K (K closed convex), and r_M∘A maps K' into K'; Schauder gives a fixed point u; if ||A u|| > M then u = (M/||Au||) A u lies in the homotopy set with ||u|| = M, contradicting the choice of M. So the statement is true as written.

## Vacuity / junk values
Hypotheses satisfiable (K = {0}, A = 0; or K = closed ball, A = 0). No junk values in the statement.

## Mechanical warnings
None.

Verdict: PASS
