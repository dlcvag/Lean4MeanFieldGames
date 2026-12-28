# Claude audit of Markov-Kernel-Pushforward-Mem-ProbSimplex

## Premises (source first)
No printed source: `sources: []`, tag `project-lemma`; GMS (2010) is context only. Standard fact: a row-stochastic matrix maps a probability (row) vector to a probability vector, j ↦ Σ_i m_i P_ij.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| ι, [Fintype ι] | standing | finite state space |
| P : ι → ι → ℝ | standing | transition kernel |
| hP : IsMarkovKernel P | standing | each row P i in the simplex (row-stochastic) |
| m : ι → ℝ | standing | distribution |
| hm : m ∈ ProbSimplex ι | standing | m a probability vector |

## Proof sketch (project lemma)
Each Σ_i m_i P_ij ≥ 0 as a sum of products of nonnegatives; Σ_j Σ_i m_i P_ij = Σ_i m_i Σ_j P_ij = Σ_i m_i = 1.

## Note against Lean (and challenge)
Lean `MFG.FiniteState.markovKernel_pushforward_mem_probSimplex`, conclusion `(fun j => ∑ i, m i * P i j) ∈ ProbSimplex ι`, matches the note. The challenge `Challenges.MFG.FiniteState.Kolmogorov` states it verbatim.

## Junk values and vacuity
Finite sums only. Satisfiable on nonempty ι (P = identity, m = a point mass).

Verdict: PASS
