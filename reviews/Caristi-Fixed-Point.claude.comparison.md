# Claude audit of Caristi-Fixed-Point

## Premises (source first)
Caristi's fixed point theorem as in Ekeland (1979) Thm 2 / Ekeland-Temam: (X,d) complete metric space, phi : X -> R lower semicontinuous and bounded below, T : X -> X with d(x,Tx) <= phi(x) - phi(Tx) for all x. Then T has a fixed point. X must be nonempty (standing; the conclusion is false on the empty space). Bounded below is essential (T x = x+1, phi = -x). No continuity of T.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| X, MetricSpace X | source |  |
| CompleteSpace X | source |  |
| Nonempty X | standing | nonempty space convention; conclusion false otherwise |
| T : X -> X | source |  |
| phi : X -> R | source |  |
| hlsc : LowerSemicontinuous phi | source |  |
| hbdd : BddBelow (range phi) | source |  |
| hT : forall x, dist x (T x) <= phi x - phi (T x) | source |  |

## Source against note / Lean
Exactly the classical theorem; conclusion exists x, T x = x. Real-valued phi: the source's phi is real-valued (and bounded below), so no restriction. No excess hypothesis. Any attempt at junk: dist and subtraction in R are total and genuine.

## Vacuity
Satisfiable: constant phi and T = id, or phi(x)=dist-based contractions. The hypotheses are not contradictory in nonempty spaces.

## Weak targets
Full theorem.

Verdict: PASS
