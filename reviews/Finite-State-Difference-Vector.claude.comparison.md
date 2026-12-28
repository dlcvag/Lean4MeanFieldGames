# Audit of Finite-State-Difference-Vector (claude)

## Premises from the source (Gomes-Mohr-Souza 2013, Sec. 2, eq. (3), p. 103; Gomes-Pimentel-Voskanyan 2016, Sec. 1.1.1, eq. (1.9), p. 10)
For u : {1,...,n} -> R and a state i, Delta_i u = (u_j - u_i)_{j != i}, the finite-state analogue of the gradient D_x u.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| iota : Type | typing | state set (no finiteness needed to define the vector) |
| u : iota -> R | source | the function on states |
| i : iota | source | the base state |

## Definition verdicts
Body: stateDiff u i := fun j => u j - u i. Carrier/type: iota -> R, indexed by all j rather than only j != i; the extra coordinate is (Delta_i u)_i = 0, which is zero, so the vector equals the source's after padding with a zero at i; the note discloses this difference. Representatives: none. Characterizes the source's notion: yes up to the harmless zero coordinate (conventions where Hamiltonians are paired against rate rows with zero row sum, or differentiated along {q : q_i = 0}, make the two equivalent; the note states this). Arbitrary choice: none; no junk values.

## Vacuity
Total function, no hypotheses; nonvacuous.

## Mechanical warnings
None.

Verdict: PASS
