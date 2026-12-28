# Claude audit of Finite-State-Probability-Simplex

## Premises (source first)
Gomes-Mohr-Souza (2010 p.310, 2013 p.102): distributions on a finite state space are nonnegative vectors with unit sum: Delta(iota) = {m : iota -> R | m_i >= 0 for all i, sum_i m_i = 1}.

## Binder table (definition)
| Binder or hypothesis | Classification | Why |
|---|---|---|
| iota : Type*, Fintype iota | source | finite state space |
| m : iota -> R | source |  |
| forall i, 0 <= m i | source |  |
| sum i, m i = 1 | source |  |

## Definition verdicts
- Body: {m | (forall i, 0 <= m i) and sum_i m i = 1}: the printed set.
- Carrier/type: Set (iota -> R), the concrete finite-dimensional normed space used by later contraction/compactness arguments; independent of any enumeration (no DecidableEq).
- Representatives: none.
- Characterizes the source's notion: equals it; for empty iota the sum is 0, not 1, so the set is empty, which is the right answer (no probability distribution on an empty set). Equivalent to Mathlib's stdSimplex.
- Arbitrary choice: none.

Verdict: PASS
