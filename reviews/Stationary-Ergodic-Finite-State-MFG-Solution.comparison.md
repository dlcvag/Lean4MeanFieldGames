# Fidelity comparison: Stationary-Ergodic-Finite-State-MFG-Solution

Auditor: codex. Date: 2026-11-29.

## Source premises recorded before opening Lean or challenge

The cited Gomes–Mohr–Souza (2013) published article is absent from literature/ (including ignored files); its bibliography entry exists, but its asserted §8, pp.133–135 locator cannot be verified locally. The [primary preprint](https://arxiv.org/pdf/1203.3173), Definition 3, (29), uses a probability vector, a value vector and a common constant, with optimal Markov rates and their invariant distribution. Its numbering differs. Local GPV §1.1.4, (1.21), p.12 is a continuum analogue, not this finite-state result. Thus a complete reconstruction of the exact cited published source is unavailable; subsequent comparisons explicitly retain this limitation.

The citation locators above were collected from note metadata/fidelity lines only; the substantive note and Lean comparison follows after this source-first record. No substantive text or reasoning from another comparison was consulted. A later filename-selection command checked author/date prefixes of review files and printed note contents only; it did not display other comparison arguments.

## Binder and hypothesis table

Each row classifies a binder or hypothesis; the explanation includes its nested quantifiers. Fields of project bundles are expanded below. `ruled` classifications use the concrete-setting generalization policy in plan.md section 14 and the independent proof sketch in this comparison; they do not claim a new owner decision.

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| ι : Type u | typing | Arbitrary finite state labels; relabeling {1,…,d}. |
| universe u | typing | Universe polymorphism only. |
| [Fintype ι] | standing | Finitely many states. |
| H : ι → (ι → ℝ) → ℝ | ruled | plan.md section 14: Separated reduced Hamiltonians; sign convention H=-h_control+F. |
| Q : ι → (ι → ℝ) → ι → ℝ | excess | Arbitrary matrix-valued map; no Markov or optimal-feedback requirement in this carrier. |
| F : (ι → ℝ) → ι → ℝ | ruled | plan.md section 14: Separated population cost on the simplex; total extension off it irrelevant. |
| u | source | Universally quantified candidate real state vector. |
| m | source | Universally quantified candidate real state vector. |
| Hbar | source | Universally quantified candidate real constant. |
| body: simplex.nonnegative | standing | For every i, m_i≥0. |
| body: simplex.mass | standing | Sum_i m_i=1. |
| body: HJB | ruled | plan.md section 14: For every i, H_i(Δ_i u)=F_i(m)+Hbar; separated sign convention. |
| body: stationary Kolmogorov | source | For every i, sum_j m_j Q(j,Δ_j u,i)=0. |
| ProbSimplex: ι | typing | Inherited finite state carrier. |
| ProbSimplex: [Fintype ι] | typing | Inherited enumeration. |
| ProbSimplex: m | typing | Candidate state vector. |
| stateDiff: ι | typing | Inherited state type. |
| stateDiff: u | typing | Value vector. |
| stateDiff: i | typing | Base state. |
| stateDiff: j | typing | Every target state: u_j-u_i. |

## Source → note → Lean

The note's equations and quantifiers match the actual declaration in `lean/MFG/Spec/FiniteState/Basic.lean` (definition) or `lean/MFG/Uniqueness/FiniteState.lean` (theorems). The note's claim that these definitions still reside outside Spec is stale. More materially, the primary cited published article is missing from literature/. The supplementary preprint confirms the role of actual optimal Markov rates, but not the note's asserted §8/eq.(42) locator. The GPV continuum analogue cannot substitute for this missing finite-state source verification. A proposal containing the same signatures is not a person's recorded decision.

The carrier independently quantifies H and Q; it neither certifies that Q is a rate generator nor connects it to optimal controls for H. The sign convention should be stated: the control paper's concave minimized Hamiltonian h corresponds to F-H here, and Q to its supergradient; the source constant κ then corresponds to -Hbar. The two theorem proofs legitimately need less, but their Fidelity sections say “Matches” the source instead of declaring an algebraic project generalization without the source's control interpretation.

## Concrete counterexample to the claimed source interpretation

Use two states and the constant matrix Q=[[1,-1],[-1,1]]. It has zero row sums and the uniform vector m=(1/2,1/2) annihilates it, but both off-diagonal entries are negative, so it is not the generator of a Markov chain. Set H_j(p)=-sum_i Q_ji p_i, F(m)_i=m_i, u=0 and Hbar=-1/2. The solution predicate holds: H_j(0)=0=1/2-1/2 and mQ=0. The supporting inequality is identically zero for all momenta; F is strictly monotone since its pairing is sum_i(m₁_i-m₂_i)². Taking both candidate solutions to be this triple therefore satisfies even every assumption of the strongest theorem in this batch. It is not a game with admissible transition rates. Thus these implications can be true for algebraic systems outside the cited source's meaning. No counterexample to their finite-sum algebra is claimed.

## Separate definition assessments

- Body: PASS as the explicitly displayed algebraic conjunction; simplex membership, HJB, and left invariant-vector equation have the correct indices and signs for that declared convention.
- Carrier/type: FAIL as an unrestricted characterization of MFG solutions: arbitrary Q and unrelated H are admitted, and the source's general density-dependent Hamiltonian/rates have also been specialized to a separated form.
- Independence of representatives: PASS. These are actual finite vectors, not a.e. classes; stateDiff(u+c)=stateDiff(u), so the free additive constant is harmless. Relabeling states preserves the sums.
- Characterization of source meaning: FAIL by the negative-rate example. Saying in Fidelity that the Markov condition is absent does not make an arbitrary matrix an optimal transition rate as claimed in “Why it matters.” It should be a clearly named equation predicate relative to separately certified game data, or have the missing data conditions.
- Arbitrary choice/junk values: PASS. Finite sums and subtraction are total, with no derivatives, integrals, division or choice operator. Empty ι has no probability vector, correctly giving no solution; every nonempty carrier has the zero-data/uniform-mass example.



## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`: 989 notes, 0 problems. No warning named this statement; in particular no argument-free Prop warning was printed for it. The global notice about 388 upstream declarations lacking notes is not a warning that this theorem assumes any of those declarations as an unproved proposition. The relevant project definitions were also inspected directly. No build, audit/approval recording, or Git write was performed. The conclusion here concerns fidelity, not a fresh kernel replay. No expected seeded-test verdicts were read.

The compact-support/restricted-measure trap, L-infinity duality trap, weak compactness in L1, and infinite-dimensional vector-target trap do not occur: the statements use concrete finite-dimensional real spaces, finite sums, classical derivatives, and/or cell integrals. Where applicable, the separate integrability and derivative checks above address the totalization traps.

Verdict: FAIL — The algebra matches the note, but unrestricted matrix data do not characterize the cited optimal-rate model, and the primary published source cannot be checked in literature/.
