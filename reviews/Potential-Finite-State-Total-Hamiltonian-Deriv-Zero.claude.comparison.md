# Claude audit of Potential-Finite-State-Total-Hamiltonian-Deriv-Zero

## Premises (source first)
No printed proof: tag `project-lemma`; `sources` lists GPV and GMS (2013) as context. GMS (2013), arXiv:1203.3173v1, §5.1, p. 27, writes the potential Hamiltonian H(u, θ) = Σ_i θ_i h̃(Δ_i u, i) + F(θ) (55), shows (12) is its Hamiltonian flow (56), and says without proof that H is preserved. The Fidelity says this is a general, project form of that sentence (Fréchet derivatives within the tangent constraint sets), not a printed theorem. Compared against standard mathematics.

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
| t, ht : t ∈ [0, T] | standing | the time at which the derivative is taken |
| hGradH : H₀(i, ·) has Fréchet derivative v ↦ -Σ_j Q_i(Δ_i u(t))_j v_j within {q : q_i = 0} at Δ_i u(t) | standing | Q_i = -∇H₀(i, ·): the rates are the (negative) gradient of the Hamiltonian, as for α* in GMS (2013) (5)–(6); stated within the subspace where Δ_i u lives |
| hGradΦ : Φ has Fréchet derivative v ↦ Σ_i F_i(m(t)) v_i within {μ : Σ μ = Σ m₀} at m(t) | standing | F = ∇Φ along the constant-mass hyperplane, where m(s) lives |

## Proof sketch (project lemma)
Let E(s) = Σ_i m_i H₀(i, Δ_i u) - Φ(m). Δ_i u(s) ∈ {q_i = 0} and m(s) ∈ {Σ μ = Σ m₀} for s ∈ [0,T] (mass conservation by hRow), so the chain rule applies within these sets. E' = Σ_i m_i' H₀_i - Σ_i m_i Σ_j Q_ij (u_j' - u_i') - Σ_i F_i m_i'. The first and third terms give Σ_i m_i' (H₀_i - F_i) = Σ_i m_i' u_i'. By zero row sums the middle term is Σ_i m_i Σ_j Q_ij u_j' = Σ_j m_j' u_j'. Hence E'(t) = 0.

## Note against Lean (and challenge)
Lean `MFG.Potential.hasDerivWithinAt_totalHamiltonian_zero`, conclusion `HasDerivWithinAt (fun s => (∑ i, m s i * H₀ i (stateDiff (u s) i)) - Φ (m s)) 0 (Icc 0 T) t`, has the note's hypotheses, with the derivatives as the stated continuous linear maps. The challenge `Challenges.MFG.Potential.FiniteState` states it verbatim.

## Junk values and vacuity
Only `HasFDerivWithinAt` and `HasDerivWithinAt` (genuine). At T = 0 the within-derivative on {0} is degenerate, as the note says; for T > 0 it is a genuine derivative. Satisfiable: H₀ = Q = Φ = F = 0 with u, m constant; nontrivially with H₀(i, p) = -½ Σ_{j≠i} (p_j)_-^2-type Hamiltonians.

## Remark (not affecting the verdict)
The challenge's docstring cites "GMS (2013), §7, Proposition 7, p. 131", which the note says does not exist in the preprint (its numbering may differ in the published version). "Omitted from challenges" is out of date.

Verdict: PASS
