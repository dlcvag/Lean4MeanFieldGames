# Claude audit of Potential-Simplex-VI-Iff-KKT-On-Support

## Premises (source first)
No printed source: `sources: []`, tag `project-lemma`; the Fidelity records the earlier wrong citations. Standard mathematics: for m* in the simplex, the VI ⟨F(m*), ν - m*⟩ ≥ 0 for all ν in the simplex holds iff F(m*) equals the multiplier λ on the support of m* and is ≥ λ off it (KKT).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| ι, [Fintype ι] | standing | finite state space |
| F : (ι → ℝ) → ι → ℝ | standing | the field |
| m_star : ι → ℝ, hm : m_star ∈ ProbSimplex ι | standing | a point of the simplex |

## Proof sketch (project lemma)
Write a = F(m*), λ = Σ_j m*_j a_j. The VI says Σ_i a_i ν_i ≥ λ for all ν ∈ Δ, i.e. (taking ν = e_i, and by convexity conversely) min_i a_i ≥ λ. (⇒) a_i ≥ λ for all i; since λ is the m*-average of a with m* ≥ 0, Σ m*_i (a_i - λ) = 0 forces a_i = λ where m*_i > 0; off the support a_i ≥ λ. (⇐) a_i ≥ λ for every i (equal on the support, ≥ off it), so Σ a_i ν_i ≥ λ Σ ν_i = λ = Σ a_i m*_i.

## Note against Lean (and challenge)
Lean `MFG.Potential.potential_vi_iff_kkt_on_support`: `(∀ ν ∈ ProbSimplex ι, 0 ≤ ∑ i, F m_star i * (ν i - m_star i)) ↔ ((∀ i, 0 < m_star i → F m_star i = ∑ j, m_star j * F m_star j) ∧ (∀ i, m_star i = 0 → ∑ j, m_star j * F m_star j ≤ F m_star i))`. Matches the note; the cases m_star i > 0 and m_star i = 0 exhaust i since m_star ≥ 0. The challenge `Challenges.MFG.Potential.FiniteState` states it verbatim.

## Junk values and vacuity
Finite sums only. Satisfiable on nonempty ι; for empty ι the hypothesis is false, correctly.

## Remark (not affecting the verdict)
The challenge's docstring "Source" line cites pages the note says were wrongly cited; "Omitted from challenges" is out of date.

Verdict: PASS
