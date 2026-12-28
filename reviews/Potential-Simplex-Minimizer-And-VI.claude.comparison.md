# Claude audit of Potential-Simplex-Minimizer-And-VI

## Premises (source first)
No printed source: `sources: []`, tag `project-lemma`; the Fidelity records that Gomes (2011) and GMS (2013) §5 state no such result and earlier citations were wrong. Standard mathematics: a continuous function on a nonempty compact convex set has a minimizer, and at a minimizer every one-sided directional derivative along a chord into the set is ≥ 0.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| ι, [Fintype ι], [Nonempty ι] | standing | nonempty finite state space |
| Φ : (ι → ℝ) → ℝ | standing | the potential |
| F : (ι → ℝ) → ι → ℝ | standing | its gradient field (coupling) |
| hCont : ContinuousOn Φ (ProbSimplex ι) | standing | continuity on the simplex |
| hDiff : s ↦ Φ(m + s(ν - m)) has derivative Σ F_i(m)(ν_i - m_i) within [0,1] at 0, for m, ν ∈ Δ | standing | F is the directional derivative of Φ along simplex chords |

## Proof sketch (project lemma)
Δ(ι) is nonempty and compact (ProbSimplex-Compact-And-Convex), so Φ attains its minimum at some m*. For ν ∈ Δ, the chord m* + s(ν - m*), s ∈ [0,1], stays in Δ (convexity), so g(s) = Φ(m* + s(ν - m*)) ≥ g(0); its right derivative at 0, Σ F_i(m*)(ν_i - m*_i), is therefore ≥ 0.

## Note against Lean (and challenge)
Lean `MFG.Potential.exists_potential_minimizer_and_vi`: `∃ m_star ∈ ProbSimplex ι, IsMinOn Φ (ProbSimplex ι) m_star ∧ ∀ ν ∈ ProbSimplex ι, 0 ≤ ∑ i, F m_star i * (ν i - m_star i)`, matching the note. The challenge `Challenges.MFG.Potential.FiniteState` states it verbatim.

## Junk values and vacuity
`HasDerivWithinAt` (genuine one-sided derivative); no integral or division. Satisfiable: Φ(m) = ½ Σ m_i², F_i(m) = m_i.

## Remark (not affecting the verdict)
The challenge's docstring "Source" line cites Gomes (2011) §II and GMS (2013) §7, citations the note itself records as wrong; the note's reading is the one checked. "Omitted from challenges" in the Fidelity is out of date.

Verdict: PASS
