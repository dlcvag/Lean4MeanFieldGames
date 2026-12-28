# Claude audit of Kolmogorov-ProbSimplex-Invariance

## Premises (source first)
No printed source for a proof: `sources: []`, tag `project-lemma`; GMS (2013), arXiv:1203.3173v1, §2.1, p. 4, asserts without proof that the Kolmogorov evolution θ^β : [0,T] → S^d stays in the simplex, which is exactly this statement (the Fidelity says the statement and proof here are the project's own). Compared against that assertion and standard mathematics.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| ι, [Fintype ι] | standing | finite state space |
| Q : ℝ → ι → ι → ℝ | standing | rate data β |
| m₀ : ι → ℝ | standing | initial datum |
| T : ℝ, hT : 0 ≤ T | standing | horizon |
| m : ℝ → ι → ℝ | standing | trajectory θ |
| hm₀ : m₀ ∈ ProbSimplex ι | standing | initial datum is a probability vector |
| hSol : IsKolmogorovSolution Q m₀ T m | standing | Kolmogorov equation (1) |
| hQ : Q(t) Markov rate matrix for t ∈ [0, T] | standing | β a transition rate matrix |
| t, ht : t ∈ [0, T] | standing | every time |

## Definitions used
`ProbSimplex ι = {m | (∀ i, 0 ≤ m i) ∧ ∑ i, m i = 1}`: the simplex S^d. `IsMarkovRateMatrix`: off-diagonal ≥ 0, rows sum to 0.

## Proof sketch (project lemma)
Mass conservation (zero row sums) gives Σ m(t) = Σ m₀ = 1; positivity preservation (Kolmogorov-Positivity-Preservation) gives m(t) ≥ 0. Together, m(t) ∈ ProbSimplex ι.

## Note against Lean (and challenge)
Lean `MFG.FiniteState.kolmogorov_mem_probSimplex`, conclusion `m t ∈ ProbSimplex ι`, has the note's hypotheses; nonnegativity of m(t) is not assumed. The challenge `Challenges.MFG.FiniteState.Kolmogorov` states it verbatim.

## Junk values and vacuity
No integral or division; `HasDerivWithinAt`. Satisfiable: Q = 0, m ≡ m₀ ∈ simplex (needs ι nonempty). For empty ι the hypothesis hm₀ is false, which is the right meaning (no probability vector exists).

Verdict: PASS
