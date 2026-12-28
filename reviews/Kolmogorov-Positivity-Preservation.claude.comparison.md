# Claude audit of Kolmogorov-Positivity-Preservation

## Premises (source first)
No printed source: `sources: []`, tag `project-lemma`; the Fidelity says the preprint GMS (2013) only asserts simplex invariance without proof and GPV Prop. 4.3 is a continuous-state analogue. Compared against standard mathematics: the forward Kolmogorov flow of a Markov rate matrix (off-diagonal ≥ 0, zero row sums) preserves componentwise nonnegativity.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| ι, [Fintype ι] | standing | finite state space |
| Q : ℝ → ι → ι → ℝ | standing | rate data |
| m₀ : ι → ℝ | standing | initial data |
| T : ℝ, _hT : 0 ≤ T | standing | horizon (redundant with ht, harmless) |
| m : ℝ → ι → ℝ | standing | trajectory |
| hm₀ : m₀ ≥ 0 | standing | nonnegative initial data |
| hSol : IsKolmogorovSolution Q m₀ T m | standing | the Kolmogorov ODE within [0, T] |
| hQ : Q(t) Markov rate matrix for t ∈ [0, T] | standing | generator property |
| t, ht : t ∈ [0, T] | standing | every time in the horizon |

## Proof sketch (project lemma)
No continuity of t ↦ Q(t) is assumed, so a Grönwall argument with a bounded diagonal is unavailable; the statement is still true. Let N(t) = Σ_i max(-m_i(t), 0), the total negative part, with N(0) = 0. At a time t where the set S of negative components is nonempty, Σ_{i∈S} m_i' = Σ_{i∈S} Σ_j m_j Q_ji = Σ_{j∉S} m_j Σ_{i∈S} Q_ji + Σ_{j∈S} m_j Σ_{i∈S} Q_ji. The first sum is ≥ 0 (m_j ≥ 0, off-diagonal Q_ji ≥ 0). In the second, Σ_{i∈S} Q_ji = -Σ_{i∉S} Q_ji ≤ 0 by zero row sums and off-diagonal signs, and m_j < 0, so it is ≥ 0 too. Hence the negative part cannot grow, and a first-exit argument (on [0, T], using only pointwise derivatives within [0, T]) shows N ≡ 0. The Lean proof is kernel-checked; this comparison concerns the statement.

## Note against Lean (and challenge)
Lean `MFG.FiniteState.kolmogorov_nonneg`, conclusion `∀ i, 0 ≤ m t i`, matches the note. The challenge `Challenges.MFG.FiniteState.Kolmogorov` states it verbatim.

## Junk values and vacuity
`HasDerivWithinAt` only; no integral; the proof's division is irrelevant to the statement. Satisfiable: Q = 0, m constant ≥ 0. The note's remark that no regularity of Q is needed is a strength, not a hidden hypothesis.

Verdict: PASS
