# Claude audit of Continuous-Time-Verification-Lower-Bound

## Premises (source first)
No printed source for this statement: the note says the sources do not print it and that it is a project lemma (its front matter carries the `project-lemma` tag). Context: Gomes, Mohr and Souza (2013), arXiv:1203.3173v1, Theorem 1 (§2.5, p. 7), a verification theorem for one player via Dynkin's formula and the Legendre inequality; GPV (2016) Thm 1.1 is the continuous-state analogue. The Lean statement is a deterministic, Kolmogorov-averaged form of that computation for one given rate trajectory α(t), which the Fidelity section says explicitly, including that it is not the source theorem and involves no optimization over controls. Convention: u'_i = H_i(t, Δ_i u) is the backward HJ equation -u' + H = 0 written without double negation (as in the docstring of `IsFiniteStateMFGSolution`).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| ι, [Fintype ι] | standing | finite state space |
| H L : ℝ → ι → (ι → ℝ) → ℝ | standing | Hamiltonian and running cost (Lagrangian), time-dependent |
| α : ℝ → ι → ι → ℝ | standing | a rate-matrix control trajectory |
| m₀ : ι → ℝ | standing | initial distribution weights |
| T : ℝ, hT : 0 ≤ T | standing | horizon |
| u m : ℝ → ι → ℝ | standing | value trajectory and distribution trajectory |
| hu : HJ ODE u'_i = H_i(t, Δ_i u) within [0, T] | standing | the HJ equation of GMS (2013) (8)/(12), sign convention as above |
| hm : IsKolmogorovSolution α m₀ T m | standing | m(0) = m₀ and m_i' = Σ_j m_j α_ji within [0, T]: the Kolmogorov equation (1) |
| hα : α(t) Markov rate matrix on [0, T] | standing | off-diagonal ≥ 0, rows sum to 0 |
| hm₀_nonneg | standing | initial weights nonnegative (a distribution) |
| hFenchel : 0 ≤ H + L + Σ_j α_ij (Δ_i u)_j on [0, T] | standing | the Legendre inequality (4) of GMS along the given control, with H the (negated) Legendre transform of L |
| hCostInt : running cost interval integrable on [0, T] | typing | needed so that ∫ is a genuine integral and not the junk value 0 |

## Proof sketch (project lemma)
Let g(t) = Σ_i m_i(t) u_i(t). Within [0, T], g' = Σ_j (Σ_i m_i α_ij) u_j + Σ_i m_i H_i = Σ_i m_i (Σ_j α_ij (Δ_i u)_j + H_i), using zero row sums. By positivity preservation (m ≥ 0, from m₀ ≥ 0 and the rate-matrix property) and hFenchel, g' ≥ -Σ_i m_i L_i, an integrable function. The one-sided FTC inequality (g differentiable within [0,T], g' ≥ φ with φ integrable gives g(T) - g(0) ≥ ∫ φ) yields Σ m₀ u(0) ≤ ∫_0^T Σ m L + Σ m(T) u(T). At T = 0 both sides agree since m(0) = m₀.

## Note against Lean (and challenge)
Lean `MFG.FiniteState.verification_le_cost_of_hj_solution` has exactly the hypotheses listed in the note (same quantifier ranges t ∈ Icc 0 T, ∀ i), the conclusion `∑ i, m₀ i * u 0 i ≤ (∫ t in 0..T, ∑ i, m t i * L t i (α t i)) + ∑ i, m T i * u T i`. The challenge `Challenges.MFG.FiniteState.Verification`, importing Mathlib and `MFG.Spec.FiniteState.Basic`, states it verbatim.

## Junk values and vacuity
Derivatives are `HasDerivWithinAt` (genuine). The integral is guarded by hCostInt. No division. Satisfiable: H = L = 0, α = 0, u and m constant, m₀ ≥ 0, any T ≥ 0; also nontrivially with H(p) = -min-type Legendre transforms. The conclusion is not trivial: it is a lower bound of the cost by the initial value.

## Constants and witnesses
None.

## Remark (not affecting the verdict)
The Fidelity's last sentence ("Omitted from challenges") is out of date. The challenge's docstring cites GPV Thm 1.1 and GMS (2013) Prop. 1 as "Source", while the note says the sources do not print it; the note's reading is the accurate one. Neither is in the fingerprint.

Verdict: PASS
