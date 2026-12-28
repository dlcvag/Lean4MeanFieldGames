# Audit of Finite-State-Strictly-Lasry-Lions-Monotone-On (claude)

## Premises from the source (Gomes-Pimentel-Voskanyan 2016, Sec. 1.1.5, eq. (1.22), p. 13; Gomes-Mohr-Souza 2013, Sec. 5, Assumption 4, p. 118)
Strict Lasry-Lions monotonicity: sum_i (F_i(m1) - F_i(m2))(m1_i - m2_i) > 0 for all m1 ≠ m2 in the domain (the simplex in the source's uses).

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| iota, Fintype iota | source | finite state space |
| K : Set (iota -> R) | source | the set on which strict monotonicity is required (the simplex in uses) |
| F : (iota -> R) -> iota -> R | source | the operator / coupling |

## Definition verdicts
Body: forall m1 in K, m2 in K, m1 ≠ m2 -> 0 < sum_i (F m1 i - F m2 i) * (m1 i - m2 i): exactly the strict inequality for distinct points. Carrier/type: Prop on (K, F). Representatives: none. Characterizes the source's notion: yes (the strict form of (1.22), with the domain a parameter K). Arbitrary choice: none; finite sums, no junk.

## Vacuity
Satisfiable (F = id on any K), and not trivial (fails for F = 0 when K has two points).

## Mechanical warnings
None.

Verdict: PASS
