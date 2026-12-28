# Claude audit of Potential-Finite-State-Total-Hamiltonian-Conservation

## Premises (source first)
No printed proof: tag `project-lemma`; `sources` lists GPV and GMS (2013) as context. GMS (2013), arXiv:1203.3173v1, §5.1, p. 27: the potential Hamiltonian (55) is preserved by the flow (56), stated in one sentence without proof. The Fidelity says this note is a general project form of that sentence. Compared against standard mathematics.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| ι, [Fintype ι] | standing | finite state space |
| H₀ : ι → (ι → ℝ) → ℝ | standing | autonomous Hamiltonian h̃(Δ_i u, i) of GMS (2013) §5.1, eq. (55) |
| Q : ι → (ι → ℝ) → ι → ℝ | standing | feedback rates as functions of Δ_i u |
| Φ : (ι → ℝ) → ℝ | standing | the potential F(θ) of eq. (55) |
| F : (ι → ℝ) → ι → ℝ | standing | its gradient, the coupling |
| m₀ : ι → ℝ, uT : (ι → ℝ) → ι → ℝ | standing | initial and terminal data (uT unused here) |
| T : ℝ | standing | horizon |
| u m : ℝ → ι → ℝ | standing | the MFG trajectories |
| hSol : IsFiniteStateMFGSolution (H₀ i p - F μ i) (Q i p) m₀ uT T u m | standing | the MFG system (12)–(13): u_i' = H₀(i, Δ_i u) - F_i(m), m_i' = Σ_j m_j Q_j(Δ_j u)_i within [0,T], m(0) = m₀, u(T) = uT(m(T)); sign convention of the Spec docstring |
| hRow : Σ_i Q_j(p)_i = 0 for all j, p | standing | rates are generators (zero row sums) |
| hT : 0 ≤ T | standing | nonempty horizon |
| hGradH : for every s ∈ [0,T], H₀(i, ·) has Fréchet derivative -Σ_j Q_i(Δ_i u(s))_j proj_j within {q : q_i = 0} at Δ_i u(s) | standing | Q = -∇H₀ along the trajectory |
| hGradΦ : for every s ∈ [0,T], Φ has Fréchet derivative Σ_i F_i(m(s)) proj_i within {μ : Σ μ = Σ m₀} at m(s) | standing | F = ∇Φ along the trajectory |
| t, ht : t ∈ [0, T] | standing | every time |

## Proof sketch (project lemma)
By Potential-Finite-State-Total-Hamiltonian-Deriv-Zero, E has derivative 0 within [0, T] at every point of [0, T]; hence E is constant on [0, T] (continuous on [0,T], zero derivative on the interior), so E(t) = E(0), and m(0) = m₀ gives the stated right-hand side.

## Note against Lean (and challenge)
Lean `MFG.Potential.totalHamiltonian_eq_initial`, conclusion `(∑ i, m t i * H₀ i (stateDiff (u t) i)) - Φ (m t) = (∑ i, m₀ i * H₀ i (stateDiff (u 0) i)) - Φ m₀`, has the note's hypotheses. The challenge `Challenges.MFG.Potential.FiniteState` states it verbatim.

## Junk values and vacuity
Genuine within-derivatives; no integral or division. Satisfiable as for the derivative note. Sign of the total Hamiltonian (Σ m H₀ - Φ) is consistent with the coupling -F in the MFG Hamiltonian; it matches GMS (55) with their F(θ) corresponding to -Φ, a relabelling that does not affect conservation.

## Remark (not affecting the verdict)
As for the derivative note: the challenge docstring's "§7, Proposition 7" citation is not in the preprint; "Omitted from challenges" is out of date.

Verdict: PASS
