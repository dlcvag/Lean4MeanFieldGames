# Fidelity comparison — Markov-Kernel-Pushforward-Mem-ProbSimplex

Auditor: codex (OpenAI). Date: 2026-11-28.

## Source premises recorded before Lean inspection

Source-verification gap recorded before reading Lean: Gomes–Mohr–Souza (2010) is in bibliography but its paper is absent from literature/. Cannot verify §2 equation (2), p. 311. Independent mathematical baseline: a finite state set, probability vector m with nonnegative entries summing to one, and a row-stochastic matrix P; the pushed vector has coordinate sum_i m_i P_ij and is again a probability vector. All m,P are universal; no witness or constant.

Verdict: FAIL

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| ι : Type* | standing | Finite state carrier in mathematical baseline; source unavailable |
| Fintype ι | standing | Finite summation over all states; source unavailable |
| P : ι → ι → ℝ | source | Claimed transition matrix; source classification provisional |
| hP : IsMarkovKernel P | source | Claimed stochastic-kernel premise; source unverified |
| hP: every row i | source | Universal row condition in claimed kernel |
| hP: every entry j, 0 ≤ P i j | source | Claimed nonnegative transition probabilities |
| hP: ∑ j, P i j = 1 | source | Claimed unit row mass |
| m : ι → ℝ | source | Claimed initial distribution |
| hm : m ∈ ProbSimplex ι | source | Claimed probability-vector premise |
| hm: every i, 0 ≤ m i | source | Claimed nonnegative mass |
| hm: ∑ i, m i = 1 | source | Claimed total mass one |
| j in pushed vector; i in inner sum | typing | Bound coordinates of matrix pushforward |

## Comparison and adversarial checks

The source gap prevents a passing fidelity audit: the bibliography contains Gomes–Mohr–Souza (2010), but literature/ does not contain the paper. Its §2 equation (2), p. 311 cannot be verified. Source-labelled rows are the claimed standard finite-state setting, not independently verified source attribution. There is no challenge attached, as requested.

The statement in `lean/MFG/FiniteState/Kolmogorov.lean:68` matches the note exactly. I expanded the current definitions in `lean/MFG/Spec/FiniteState/Basic.lean`: `ProbSimplex` is nonnegative coordinates AND sum one; `IsMarkovKernel` means every row belongs to that simplex. There are no other fields. The note’s claim that these definitions currently live outside Spec/ is stale: Basic.lean now re-exports their Spec module. That is a metadata correction, not a defect in the displayed mathematics.

Definition sub-verdicts: body PASS (exact positivity and mass clauses); carrier/type PASS (a set of concrete real vectors on finite states); representative independence PASS (no quotient); characterization PASS mathematically (precisely probability vectors and row-stochastic kernels), but source attribution unverified; arbitrary-choice independence PASS (finite sums and predicates, no choice or fallback).

Independent proof: each output coordinate is a sum of nonnegative products. Exchange the two finite sums to get ∑_i m_i(∑_j P_ij)=∑_i m_i=1. Hence both required simplex clauses follow with no extra assumption. P=identity and any point mass give non-vacuous examples on a nonempty finite type. On the empty type hm is impossible since the sum is zero; this legitimate boundary case does not make the general theorem vacuous. The result contains no derivative, integral, division, constant or existential witness. Row versus column orientation is correct. The target is the whole asserted invariance lemma and does not purport to prove an MFG existence theorem. None of the listed analysis traps applies.

Counterexample status: none to the mathematics; the proof above rules one out. FAIL is solely the unverified mandatory source comparison (with stale location prose also noted). A source-verification failure cannot honestly be accompanied by a mathematical counterexample to a true finite-sum identity.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 986 notes and 0 problems. Its five task-status warnings concern FGU/GPSM notes, not this statement; the aggregate 388 upstream declarations without notes is not a fixed-Prop warning. No warning for this statement was printed. No argument-free project Prop occurs in its statement closure. This was a fidelity inspection, not a rebuild or a new proof-check certification. No other system’s comparison was read.
