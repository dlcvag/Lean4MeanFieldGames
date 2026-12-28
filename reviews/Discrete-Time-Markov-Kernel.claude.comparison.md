# Claude audit of Discrete-Time-Markov-Kernel

## Premises (source first)
Gomes-Mohr-Souza (2010) Sec 2 p.310: a transition matrix P on a finite state set has nonnegative entries and each row sums to 1, i.e. each row P_i is a probability vector.

## Binder table (definition)
| Binder or hypothesis | Classification | Why |
|---|---|---|
| iota : Type*, Fintype iota | source | finite state space |
| P : iota -> iota -> R | source |  |
| forall i, P i in ProbSimplex iota | source | rows are probability vectors |

## Definition verdicts
- Body: IsMarkovKernel P := forall i, P i in ProbSimplex iota with ProbSimplex = {m | (forall i, 0 <= m i) and sum m = 1}: exactly nonnegative entries and unit row sums.
- Carrier/type: Prop on real matrices indexed by a finite type; no DecidableEq needed.
- Representatives: no quotient is involved.
- Characterizes the source's notion: yes, an iff with the textbook definition (rows nonnegative summing to 1). Empty iota: vacuously true for the empty matrix, which is the correct degenerate reading (and ProbSimplex of an empty type is empty, so no row exists to violate it).
- Arbitrary choice: none; no junk values, divisions or Classical.choose.

## Mechanical warnings
None; the Prop has arguments.

Verdict: PASS
