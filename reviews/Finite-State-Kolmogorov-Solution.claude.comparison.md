# Claude audit of Finite-State-Kolmogorov-Solution

## Premises (source first)
Gomes-Mohr-Souza (2013) Sec 2 eq (2) p.102: the population distribution m(t) on a finite state space with time-dependent rates Q(t) solves the forward Kolmogorov (master) equation m_i'(t) = sum_j m_j(t) Q_{ji}(t) on [0,T] with m(0) = m_0. (Rate matrix: Q_{ij} >= 0 off the diagonal, rows summing to zero; then the equation conserves total mass.) Derivative at the endpoints is one-sided.

## Binder table (definition)
| Binder or hypothesis | Classification | Why |
|---|---|---|
| iota finite type | source |  |
| Q : R -> iota -> iota -> R (rate family) | source |  |
| m0 : iota -> R | source |  |
| T : R | source | horizon |
| m : R -> iota -> R (trajectory) | typing | total function on R so real calculus applies; only values on [0,T] matter apart from m 0 = m0 |
| m 0 = m0 | source |  |
| forall t in Icc 0 T, forall i, HasDerivWithinAt (s -> m s i) (sum_j m t j * Q t j i) (Icc 0 T) t | source |  |

## Definition verdicts
- Body: matches the forward equation, derivative within [0,T] (one-sided at the endpoints). Index convention Q t j i = rate from j to i matches the rows-sum-to-zero rate matrix and conserves sum_i m_i.
- Carrier/type: Prop on real trajectories; no Markov-rate hypothesis is built in (added by the theorems that need it, as the note says).
- Representatives: m is a genuine function; values outside [0,T] are irrelevant except m 0 for T < 0, where [0,T] is empty and only m 0 = m0 is constrained: a degenerate corner that is documented and harmless. For T = 0, HasDerivWithinAt within the singleton holds for any derivative, so only m 0 = m0 matters, again the correct degenerate content (a trajectory on a point).
- Characterizes the source's notion for T > 0: yes. HasDerivWithinAt is the genuine predicate, not `deriv`, so no junk zero derivative can satisfy it spuriously.
- Arbitrary choice: none.

Verdict: PASS
