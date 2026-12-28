# Claude audit of Markov-Rate-Matrix-Weak-Generator-Identity

## Premises (source first)
No printed source: `sources: []`, tag `project-lemma`; the Fidelity names the nearest printed statements (the generator formula A_i(φ) = ν_i·Δ_i φ of GMS (2013) §2.4 and Dynkin's formula (10)) and says this identity is their algebraic dual. Compared against standard linear algebra.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| ι, [Fintype ι] | standing | finite state space |
| Q : ι → ι → ℝ | standing | rate matrix |
| hQ : IsMarkovRateMatrix Q | standing | generator; only the zero row sums are used, as the note says |
| m φ : ι → ℝ | standing | arbitrary vectors |

## Proof sketch (project lemma)
Σ_i (Σ_j m_j Q_ji) φ_i = Σ_j m_j Σ_i Q_ji φ_i = Σ_j m_j Σ_i Q_ji (φ_i - φ_j) + Σ_j m_j φ_j Σ_i Q_ji, and the last sum is 0 by zero row sums. With `stateDiff φ j i = φ i - φ j` this is the stated identity.

## Note against Lean (and challenge)
Lean `MFG.FiniteState.sum_mul_markovRateMatrix_eq_sum_stateDiff`: `∑ i, (∑ j, m j * Q j i) * φ i = ∑ j, m j * ∑ i, Q j i * stateDiff φ j i`, the note's identity. The challenge states it verbatim.

## Junk values and vacuity
Finite sums only. Holds for Q = 0. Not trivial for Q ≠ 0.

Verdict: PASS
