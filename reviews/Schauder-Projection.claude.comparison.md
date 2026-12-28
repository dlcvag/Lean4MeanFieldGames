# Claude audit of Schauder-Projection

## Premises (source first)
Evans PDE 9.2.2, proof of Thm 3 (Schauder), Step 1: K compact in a Banach space, eps > 0; cover K by finitely many balls B(y_i, eps) with y_i in K, and set P(u) = sum w_i(u) y_i / sum w_j(u) with w_i = max(eps - ||u - y_i||,0). Then P is continuous on K, P(K) lies in the convex hull of the centers, and ||P(u) - u|| < eps on K. K nonempty is implicit.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| X, NormedAddCommGroup, NormedSpace R | source | completeness unused, omitted |
| K : Set X | source |  |
| hK_ne : K.Nonempty | typing | needed for a nonempty center set s; source implicitly nonempty |
| hK_compact : IsCompact K | source |  |
| eps, hepsilon : 0 < eps | source |  |

## Source against note / Lean
Conclusion exists finite s nonempty, s subset K, P continuous on K with MapsTo P K (convexHull s) and ||P u - u|| < eps for u in K. This is exactly Step 1's output; dropping completeness is a harmless strengthening (the construction never uses it). The definition of P is not part of the statement, only its existence, so the statement is not a lemma in disguise: it provides the finite center set and map with all properties.

## Vacuity / junk
Satisfiable (any nonempty compact). The convex hull and norm are genuine; no division by zero issue is exposed since only existence is claimed (and the proof uses the sum being positive on K).

## Weak targets
Not weak: includes continuity, hull containment and the eps-approximation.

Verdict: PASS
