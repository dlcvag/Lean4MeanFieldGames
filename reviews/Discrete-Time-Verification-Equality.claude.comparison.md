# Claude audit of Discrete-Time-Verification-Equality

## Premises (source first)
No printed source: `sources: []`, tag `project-lemma`, and the Fidelity says no source prints it (Gomes, Mohr and Souza (2010) is context only). Compared against standard mathematics: along a fixed kernel sequence P(k), if u satisfies the one-step Bellman equation with equality and m evolves forward under P, then Σ m(k) u(k) telescopes into the accumulated cost plus the terminal term.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| ι, [Fintype ι] | standing | finite state space |
| N : ℕ | standing | horizon |
| c : ℕ → ι → (ι → ℝ) → ℝ | standing | one-step cost of a row |
| u m : ℕ → ι → ℝ | standing | value and distribution |
| P : ℕ → ι → ι → ℝ | standing | the policy's transition matrices (no stochasticity needed, as the note says) |
| hm_step : m(k+1)_j = Σ_i m(k)_i P_ij(k) for k < N | standing | forward step |
| hu_eq : u(k)_i = c(k,i,P_i(k)) + Σ_j P_ij(k) u(k+1)_j for k < N | standing | Bellman equation along the policy |

## Proof sketch (project lemma)
Multiply hu_eq by m(k)_i and sum over i: Σ_i m(k)_i u(k)_i = Σ_i m(k)_i c(k,i,P_i(k)) + Σ_j (Σ_i m(k)_i P_ij(k)) u(k+1)_j = Σ_i m(k)_i c(…) + Σ_j m(k+1)_j u(k+1)_j. Induction on K ≤ N gives the prefix identity; K = N is the claim. No sign of m or P is used, since only equalities are summed.

## Note against Lean (and challenge)
Lean `MFG.FiniteState.discrete_time_verification_eq_cost` has exactly the note's hypotheses and the conclusion `∑ i, m 0 i * u 0 i = (∑ k ∈ Finset.range N, ∑ i, m k i * c k i (P k i)) + ∑ i, m N i * u N i`. The challenge `Challenges.MFG.FiniteState.Verification` states it verbatim.

## Junk values and vacuity
Finite sums only; no derivatives, integrals or divisions. Satisfiable for every N (c = 0, u = 0, P = identity, m constant). Dropping the Markov-kernel hypothesis makes the statement stronger, not vacuous.

Verdict: PASS
