# Claude audit of ProbSimplex-Compact-And-Convex

## Premises (source first)
No printed source: `sources: []`, tag `project-lemma`; GMS (2013) uses compactness and convexity of S^d without proof. Standard fact: the probability simplex in R^ι, ι finite, is compact and convex.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| ι : Type*, [Fintype ι] | standing | finite state space (empty allowed) |

## Definitions used
`ProbSimplex ι = {m | (∀ i, 0 ≤ m i) ∧ ∑ i, m i = 1}` in `ι → ℝ` with its product topology: the simplex S^d.

## Proof sketch (project lemma)
Closed: intersection of closed half-spaces and a closed hyperplane. Bounded: 0 ≤ m_i ≤ Σ m = 1. Compact by Heine–Borel in finite dimension. Convex: the defining conditions are preserved by convex combinations. For empty ι the sum is 0 ≠ 1, so the set is empty, compact and convex.

## Note against Lean (and challenge)
Lean `MFG.FiniteState.isCompact_and_convex_probSimplex (ι) [Fintype ι] : IsCompact (ProbSimplex ι) ∧ Convex ℝ (ProbSimplex ι)` matches the note. The challenge `Challenges.MFG.FiniteState.Kolmogorov` states it verbatim.

## Junk values and vacuity
No hypotheses beyond typing. Not vacuous.

Verdict: PASS
