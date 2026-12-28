# Fidelity audit (claude): Markov-Transition-Rate-Matrix

## Premises from the source
Gomes, Mohr and Souza (2013), Section 2: for a finite state space, a transition rate matrix Q = (Q_ij) is the infinitesimal generator of a continuous-time Markov chain: off-diagonal entries are nonnegative (jump rates) and every row sums to zero (equivalently Q_ii = minus sum over j not equal to i of Q_ij, so Q_ii <= 0). This is also the standard Q-matrix definition.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| iota finite type (Fintype iota) | source | finite state space |
| Q : iota -> iota -> R | source | the matrix |
| for all i j, i not equal j, 0 <= Q i j | source | nonnegative off-diagonal rates |
| for all i, sum over j of Q i j = 0 | source | zero row sums |

## Note against Lean
Lean: IsMarkovRateMatrix Q := (forall i j, i != j -> 0 <= Q i j) and forall i, sum_j Q i j = 0. Exactly the note and the standard definition. The sum is a finite sum over a Fintype, no junk. No decidable-equality assumptions needed since the hypothesis uses the logical i != j.

## Definition verdicts
Body: correct and characterizes generator matrices of continuous-time finite-state chains. Carrier: iota to iota to R. No representatives issue. No arbitrary choice. Zero matrix satisfies it (vacuity); empty iota is allowed and gives a trivially true property, harmless. Mechanical: it is a Prop with arguments, no argument-free Prop.

Verdict: PASS
