# Claude audit of Torus-Weak-Gradient-Zero-On-Level-Set

## Premises (source first)
Evans-Gariepy Thm 4.4(iv) (p.153): for f in W^{1,p}_loc (1 <= p < infinity), Df = 0 a.e. on {f = 0}; consequently for every level c, Df = 0 a.e. on {f = c} (apply to f - c, which is in W^{1,1} on a finite-measure space). On the torus with normalized Haar measure, 1 <= p <= infinity (finite measure gives W^{1,p} subset W^{1,1}).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N | source |  |
| p : ENNReal, Fact (1 <= p) (endpoint p = infinity allowed) | source |  |
| u : W1p d p | source |  |
| c : R | source | every fixed level |
| i : Fin d | source |  |

## Source against note / Lean
Conclusion: for torusMeasure-a.e. x, value u x = c implies gradient i u x = 0, evaluated at representatives of the Lp classes; invariant under changes on null sets. For each fixed c and i (not a single null set for all c), which is the correct and standard statement. True: finite measure gives u in W^{1,1}, constants have zero weak gradient and are integrable on the torus, so u - c in W^{1,1} has the same weak gradient; apply the zero-set theorem. The p = infinity case is included, as section 14 asks.

## Vacuity / junk
d = 0 vacuous in the coordinate, the right degenerate meaning. No integrals or divisions.

Verdict: PASS
