# Claude audit of Schaefer-Fixed-Point

## Premises (source first)
Evans PDE 9.2.2 Thm 4 (Schaefer): X real Banach, A : X -> X continuous and compact (bounded sequences have images with convergent subsequences). Suppose {u in X : u = lambda A[u] for some 0 <= lambda <= 1} is bounded. Then A has a fixed point.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| X, NormedAddCommGroup, NormedSpace R | source |  |
| CompleteSpace X | source | Banach |
| A : X -> X, hA_cont : Continuous A | source |  |
| hA_compact : forall bounded s, IsCompact (closure (A '' s)) | source | Evans's compact map; equivalent in a normed space to the sequential formulation: relatively compact image of bounded sets iff every bounded sequence's image has a convergent subsequence |
| h_bdd : IsBounded {u / exists t in Icc 0 1, u = t . A u} | source |  |

## Source against note / Lean
Conclusion exists u, A u = u. All hypotheses are the source's; the compactness reformulation is equivalent: a metric space closure is compact iff every sequence in it has a convergent subsequence, and a subsequence argument handles sequences in the closure. No weakening.

## Vacuity / junk
Satisfiable (constant maps; A with small norm). No integrals or division.

## Weak targets
Full theorem (Schaefer on all of X).

Verdict: PASS
