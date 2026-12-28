# Fidelity comparison — Markov-Rate-Matrix-Weak-Generator-Identity

Auditor: codex (OpenAI). Date: 2026-11-28.

## Source premises recorded before Lean inspection

Source-verification gap recorded before reading Lean: Gomes–Mohr–Souza (2013) is absent from literature/, so §2 p. 104 cannot be checked. GPV §1.1.2 Proposition 1.2 (printed p. 11) is the continuous-state transport equation for pushforward probability measures under a Lipschitz flow, not this finite-state matrix identity. Independent baseline: for every finite-state rate matrix Q with nonnegative off-diagonal entries and zero row sums, every real m and test vector u, sum_j(sum_i m_i Q_ij)u_j = sum_i m_i sum_j Q_ij(u_j-u_i). Only zero row sums are used algebraically.

Verdict: FAIL

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| ι : Type* | standing | Finite state carrier in mathematical baseline; source unavailable |
| Fintype ι | standing | Finite sums; source unavailable |
| Q : ι → ι → ℝ | source | Claimed rate matrix; source classification provisional |
| hQ : IsMarkovRateMatrix Q | source | Claimed Markov-generator premise; source unverified |
| hQ: every i,j, i ≠ j → 0 ≤ Q i j | source | Off-diagonal positivity in claimed rate definition; not used algebraically |
| hQ: every i, ∑ j, Q i j = 0 | source | Claimed zero row sums |
| m : ι → ℝ | ruled | plan.md section 14: finite linear identity extends to all signed weights, proof below |
| φ : ι → ℝ | source | Arbitrary test vector in claimed identity |
| stateDiff: vector argument u | typing | Actual argument φ |
| stateDiff: base state j | typing | Row index |
| stateDiff: output state i | typing | Column index; value φ i - φ j |
| i,j in both finite sums | typing | Bound finite indices |

## Comparison and adversarial checks

FAIL records the missing Gomes–Mohr–Souza (2013) source under literature/. The exact-match assertion for §2 p. 104 cannot be certified. I checked GPV §1.1.2 Proposition 1.2, printed pp. 11–12: it is the continuous transport equation for probability pushforwards under a Lipschitz vector field, providing the stated analogy, not the discrete matrix theorem itself. Source-labelled rows in the table are provisional claims to verify when the paper is available.

`lean/MFG/FiniteState/Kolmogorov.lean:96` matches the note, including orientation Q j i and difference φ i-φ j. No challenge was supplied. Current definitions are in `lean/MFG/Spec/FiniteState/Basic.lean`, contrary to the stale note’s location explanation. Expanded `IsMarkovRateMatrix` has precisely off-diagonal nonnegativity and zero row sums; it hides neither invariance nor the desired identity. `stateDiff` is literally subtraction of the base coordinate.

Definition sub-verdicts: body PASS for rate matrix and state difference; carrier/type PASS (real matrices and vectors); representative independence PASS (pointwise functions, no quotient); characterization PASS mathematically (zero row sums force the usual negative outgoing diagonal); arbitrary-choice independence PASS (no chosen representative or default). Attribution to the absent source remains unverified.

Independent proof of the signed-weight generalization under plan.md section 14: expand the right side as ∑_j m_j∑_i Q_ji φ_i - ∑_j m_j φ_j∑_i Q_ji. The second term is zero by row sums; exchange the remaining finite sums to recover the left side. This proves it for all real m, without positivity or mass one, which is useful when subtracting probability trajectories. Off-diagonal positivity is unused but is part of the explicitly named Markov setting, not a hidden premise encoding the conclusion.

No constants or witnesses are concluded. Q=0 and arbitrary m,φ satisfy the assumptions, even on an empty state type. A nontrivial two-state example Q=[[-a,a],[b,-b]], a,b≥0, tests the difference orientation. No junk derivatives, integrals, or division occur; no weak compactness, support, or duality traps arise. Counterexample status: none to this valid algebraic identity. The fail is missing source evidence; it must not be reported as a refutation of the theorem.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 986 notes and 0 problems. Its five task-status warnings concern FGU/GPSM notes, not this statement; the aggregate 388 upstream declarations without notes is not a fixed-Prop warning. No warning for this statement was printed. No argument-free project Prop occurs in its statement closure. This was a fidelity inspection, not a rebuild or a new proof-check certification. No other system’s comparison was read.
