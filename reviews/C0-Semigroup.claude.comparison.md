# Claude audit of C0-Semigroup

## Premises (source first)
Evans PDE 7.4.1 Def (i) and conditions (4)-(6) (printed pp.434-435): a family {S(t)}_{t>=0} of bounded linear operators on a real Banach space X is a C_0 semigroup if S(0) = I, S(s+t) = S(s)S(t) for s,t >= 0 and t |-> S(t)u is continuous from [0,infinity) into X for every u.

## Binder table (definition)
| Binder or hypothesis | Classification | Why |
|---|---|---|
| X real normed space (completeness omitted) | ruled | plan.md section 14, "normed, Banach or Hilbert as the argument requires"; the predicate needs no completeness, and uses of it add CompleteSpace as needed |
| S : R -> X ->L[R] X | typing | a total function on R so real calculus applies; values for t < 0 are not constrained |
| map_zero : S 0 = id | source |  |
| map_add : forall t s >= 0, S (t+s) = S t o S s | source |  |
| strong_continuous : forall u, ContinuousOn (t -> S t u) (Ici 0) | source |  |

## Definition verdicts
- Body: the three Evans axioms on [0,infinity), exactly.
- Carrier/type: structure into Prop on ℝ → X →L[ℝ] X. Values at t < 0 are unconstrained; is it independent of them? ContinuousOn on Ici 0 uses only values on [0,infinity) (continuity within the set), the other two clauses involve t, s >= 0. So the predicate depends only on the restriction to [0,infinity): well defined independent of the extension.
- Characterizes the source's notion: yes; a semigroup on [0,infinity) corresponds to the restriction of any extension. The relaxation from Banach to normed is a strictly weaker hypothesis for a definition, which is harmless (Evans's definition does not use completeness in the three conditions).
- Arbitrary choice: none, no Classical.choose or junk values.

## Mechanical warnings
None.

Verdict: PASS
