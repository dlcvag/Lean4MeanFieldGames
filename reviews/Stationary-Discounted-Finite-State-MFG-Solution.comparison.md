# Fidelity comparison: Stationary-Discounted-Finite-State-MFG-Solution

Auditor: codex. Date: 2026-11-29.

## Premises reconstructed before reading the note statement or Lean

The cited Gomes–Mohr–Souza (2013) article is not present among literature/ files (including hidden-file search); the bibliography entry's file field is empty. Its premises cannot be reconstructed from a title or abstract. The available second source, literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex, Problem 1 (prob.smfg), states on the torus −u−H(x,Du,m)+V=0 and m−div(mD_pH)−1=0, with nonnegative density; its strong solution definition relaxes HJ equality on vacuum. It is a continuum, unit-discount, uniform-inflow system, not the finite-state equation with arbitrary β and m₀. The finite-state analogue must be identified as a derived project definition, or supported by an available matching source.

Verdict: FAIL — The note accurately transcribes its predicate, but the claimed source match is unverified and the available source is a different system.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source or ruling |
|---|---|---|
| ι : Type* | typing | State carrier |
| [Fintype ι] | typing | Finite sums and vectors |
| β : ℝ | excess | Arbitrary sign not sourced; positive unit discount in the available continuum source |
| H | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis |
| Q | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis |
| F | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis |
| m₀ | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis; arbitrary real vector |
| u | typing | Candidate value vector |
| m | typing | Candidate distribution |
| ProbSimplex: ∀ i, 0≤m_i | standing | Probability distribution convention |
| ProbSimplex: ∑ i m_i=1 | standing | Probability mass normalization |
| HJB conjunct: ∀ i, βu_i+H_i(Δ_i u)=F_i(m) | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis |
| Kolmogorov conjunct: ∀ i, β(m_i−m₀_i)=∑j m_j Q_ji(Δ_j u) | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis |
| stateDiff: i | typing | Origin state |
| stateDiff: j | typing | Destination coordinate; value u_j−u_i |

## Source → note → Lean

Read `lean/MFG/Spec/FiniteState/Basic.lean:131`, along with `ProbSimplex` and `stateDiff`. There is no challenge. The prose and Lean both require simplex membership, HJB at every state, and the displayed discounted master equation; the signs and index order agree. No structural relation between H and Q, Markov-rate condition, positivity of β, or simplex membership of m₀ is hidden in this predicate. The note acknowledges the last two omissions. Its comment that the definition still resides outside Spec is stale.

The 2013 paper cited as an exact match is absent from literature/ (including the untracked/hidden-file inventory); the bibliography provides no local file. I did not substitute a paper's title/abstract for its actual definitions. The available Ferreira–Gomes–Üçer source is a continuum torus equation with unit discount and unit inflow and a weak solution notion allowing HJ inequality at vacuum. It cannot authenticate the discrete definition just by analogy. In the table, `excess` means not authenticated by a verified source or recorded ruling in this audit; it does not claim the algebraic predicate is inconsistent. A project-definition account with explicit derivation could fix the provenance, but the current Fidelity says “Matches” rather than admitting that status.

Counterexample to identifying the entire predicate with a positive-discount source definition: take a one-state type, β=0, H=Q=F=0, m=1, m₀=−5 and u=7. The Lean predicate is true: both equations are 0=0 and m is a probability distribution. This is not a positive-discount system with inflow distribution. This is a separating example for the claimed source characterization, not a contradiction of the note's explicitly broad algebraic formula. For a nonzero negative discount β=−1, H=Q=F=0, u=0 and m=m₀=1 also satisfies it.

## Separate definition verdicts

- Body: PASS against the note's three algebraic conditions.
- Carrier/type: PASS for a parameterized predicate on real vectors; a finite state type may be empty, in which case the simplex is empty and there is no solution. No nonemptiness was silently required to typecheck.
- Independence of representatives: PASS. These are functions on a finite type, not quotient representatives; finite sums do not depend on an enumeration.
- Characterization of the cited source object: FAIL. The missing source prevents checking it, and the arbitrary-sign parameter domain is demonstrably broader than positive discount. The available continuum source is not an exact replacement.
- Arbitrary choice/junk value: PASS. The definition uses conjunctions and finite sums, not `Classical.choose`, derivatives, integrals or division.

Non-vacuity with genuine game-shaped data: any nonempty finite type, β=1, H=Q=F=0, u=0, m=m₀ a probability distribution works. The definition need not encode every assumption of a later uniqueness theorem, but that does not resolve a claimed printed-source match. There are no theorem constants or existential witnesses. No source correction or library edit was made.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 989 notes, 0 problems. The five FGU/GPSM task-status warnings are unrelated to this note; the aggregate 388 upstream declarations without notes is not a zero-argument-Prop warning. No warning specific to this statement was printed. I inspected the project predicates and their fields; there is no assumed argument-free Prop in this closure. This audit did not rebuild Lean, run audit/approval commands, or read another comparison.
