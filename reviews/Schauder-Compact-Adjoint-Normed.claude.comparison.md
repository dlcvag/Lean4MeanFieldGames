# Claude audit of Schauder-Compact-Adjoint-Normed

## Premises (source first)
Friedman, Foundations of Modern Analysis, Thm 5.1.4 (Schauder): X normed, Y Banach over K (R or C), T : X -> Y bounded linear; T compact iff its Banach adjoint T* : Y* -> X* (T* y*)(x) = y*(Tx) is compact. Completeness of X is not needed; completeness of Y is.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| K : RCLike | source | K = R or C |
| X normed space over K | source |  |
| Y normed space over K | source |  |
| CompleteSpace Y | source | Banach codomain |
| T : X ->L[K] Y | source |  |

## Source against note / Lean
IsCompactOperator T iff IsCompactOperator (precomp K T), with precomp the adjoint map on duals Y ->L K to X ->L K, pre-composition with T. This is the printed adjoint. Mathlib's IsCompactOperator (image of a neighbourhood of 0 relatively compact) is equivalent to the source's bounded-sets-to-relatively-compact for bounded linear maps between normed spaces. No restriction or extra hypothesis; the Y complete hypothesis is exactly the source's and is needed for the converse.

## Vacuity / junk
Satisfiable; no partial operations; precomp is a total continuous linear map, with no junk.

## Weak targets
Complete biconditional.

Verdict: PASS
