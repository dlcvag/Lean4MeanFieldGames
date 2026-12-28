# Audit of Finite-State-Lasry-Lions-Monotone-On (claude)

## Premises from the source (Gomes-Mohr-Souza 2010 Sec. 2.2 p. 313; 2013 Sec. 5 p. 118; Gomes-Pimentel-Voskanyan 2016, Sec. 1.1.5, eq. (1.22), p. 13)
The coupling F : (distributions) -> R^n is monotone (Lasry-Lions): sum_i (F_i(m1) - F_i(m2))(m1_i - m2_i) >= 0 for all m1, m2 in the domain (the simplex in the source; the definition is parametrized by a set K).

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| iota, Fintype iota | source | finite state space |
| K : Set (iota -> R) | source | the set on which monotonicity is required (the simplex when used) |
| F : (iota -> R) -> iota -> R | source | the operator / coupling |

## Definition verdicts
Body: forall m1 in K, m2 in K, 0 <= sum_i (F m1 i - F m2 i) * (m1 i - m2 i): exactly the displayed inequality (non-strict form of (1.22)). Carrier/type: Prop on (K, F). Well defined independent of representatives: no representatives. Characterizes the source's notion: yes; generalizing the domain from the simplex to an arbitrary K only parametrizes the definition and the source's notion is the instance K = simplex. Arbitrary choice: none; finite sum, no junk values.

## Vacuity
Satisfiable (F = 0, F = id) and not trivially true (fails for F = -id).

## Mechanical warnings
None: the Prop has arguments, so it is not a fixed claim.

Verdict: PASS
