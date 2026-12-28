# Claude audit of Kolmogorov-Mass-Conservation

## Premises (source first)
No printed source: `sources: []`, tag `project-lemma`, and the Fidelity says no source prints it (GMS (2013) §2.1 and GPV §4.1 Prop. 4.1 are context only). Compared against standard mathematics: along the forward Kolmogorov ODE m_i' = Σ_j m_j Q_ji, total mass is conserved whenever every row of Q sums to zero.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| ι, [Fintype ι] | standing | finite state space |
| Q : ℝ → ι → ι → ℝ | standing | time-dependent rate data |
| m₀ : ι → ℝ | standing | initial data (signed allowed) |
| T : ℝ, hT : 0 ≤ T | standing | horizon |
| m : ℝ → ι → ℝ | standing | trajectory |
| hSol : IsKolmogorovSolution Q m₀ T m | standing | m(0) = m₀ and m_i' = Σ_j m_j Q_ji within [0, T] |
| hRow : Σ_i Q_ji(t) = 0 for t ∈ [0, T], all j | standing | zero row sums, the only property used |
| t, ht : t ∈ [0, T] | standing | every time in the horizon |

## Proof sketch (project lemma)
(Σ_i m_i)' = Σ_i Σ_j m_j Q_ji = Σ_j m_j Σ_i Q_ji = 0 within [0, T]. A function with derivative 0 within [0, T] at every point is constant on [0, T] (it is continuous there and has zero derivative on the interior), so Σ m(t) = Σ m(0) = Σ m₀.

## Note against Lean (and challenge)
Lean `MFG.FiniteState.kolmogorov_sum_eq_initial`, conclusion `∑ i, m t i = ∑ i, m₀ i`, has exactly the note's hypotheses; `hRow : ∀ t ∈ Icc 0 T, ∀ j, ∑ i, Q t j i = 0` is "Σ_i Q_ji(t) = 0". The challenge `Challenges.MFG.FiniteState.Kolmogorov` states it verbatim.

## Junk values and vacuity
`HasDerivWithinAt` only; no integral or division. Satisfiable: Q = 0, m constant. T = 0 reduces to m(0) = m₀.

Verdict: PASS
