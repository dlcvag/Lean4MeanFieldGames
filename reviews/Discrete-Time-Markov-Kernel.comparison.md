# Fidelity comparison: Discrete-Time-Markov-Kernel

Auditor: codex. Date: 2026-11-28. No other system's comparison was read.

## Source premises reconstructed before inspecting Lean bodies

The cited 2010 paper is absent under literature/. Checked https://arxiv.org/pdf/0903.1620, §1 p. 2. A transition probability Pij goes from i to j. Every entry is nonnegative, and each row sums to one; matrices are elements of S^d, where S is the probability simplex. The forward equation sums pi_i Pij over origins i. No strict positivity, symmetry, column normalization or irreducibility belongs to the definition.

Verdict: PASS — the definition precisely characterizes row-stochastic finite matrices.

## Binder table

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| universe of ι | typing | Index-type universe. |
| ι : Type | typing | Relabels the finite state set. |
| Fintype ι | standing | Finitely many states in the source. |
| P : ι → ι → real | source | Transition matrix, origin index first. |
| i : ι, universally quantified row | source | Every starting state must have a probability row. |
| j : ι in row nonnegativity | source | Every destination has nonnegative probability. |
| 0 ≤ P i j | source | Expanded ProbSimplex conjunct. |
| j : ι in the row sum | typing | Finite-sum binder. |
| sum_j P i j = 1 | source | Expanded ProbSimplex conjunct. |

`ProbSimplex` is a predicate-defined set, not a structure carrying undisclosed fields. All of its constraints are expanded above.

## Comparisons and definition verdicts

The note's row-simplex statement and `∀ i, P i ∈ ProbSimplex ι` in `lean/MFG/Spec/FiniteState/Basic.lean` agree exactly. Expanding ProbSimplex gives nonnegativity and row sum one. The source's matrix orientation is preserved. In particular there is no transposition to column-stochasticity. The source preprint, rather than the unavailable journal PDF, verifies the formula; exact journal page numbering was not independently checked.

- Body: PASS. Exactly row stochasticity.
- Carrier/type: PASS. A real finite matrix, with no unnecessary positivity or irreducibility restriction.
- Representative independence: PASS. Ordinary functions are extensional; no quotient or a.e. representative is involved. Relabeling states by a bijection preserves the finite sums.
- Characterization: PASS. Each row is a probability vector if and only if the predicate holds.
- Arbitrary choice: PASS. No chosen minimizer or default value appears.

The identity matrix is a witness on every finite index type. On a two-state space the matrix with both rows (1,0) passes, confirming column sums need not be one. The all-zero two-state matrix fails the row-sum condition. On the empty state space the unique empty matrix passes vacuously, as the note explicitly states; this is harmless for the matrix definition and does not assert existence of an empty-state probability distribution. There are no derivatives, integrals or divisions. This is the needed definition, not a claim that stochastic dynamics or optimality has been proved. All four listed analytic traps are inapplicable. The Fidelity sentence saying the declaration is outside Spec is stale: its actual module is `MFG.Spec.FiniteState.Basic`, as the generated section already reports; that is a location correction, not a mathematical mismatch.


## Mechanical warnings and scope of this audit

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this declaration and no argument-free Prop warning in its closure. Its two failures concern stale generated book editions; its five task-status warnings concern other papers. These do not certify or refute this statement. The relevant definition closure was inspected directly. No other comparison, seeded-answer fixture, audit-record command, or git-writing command was used. This is a fidelity audit, not a new build or proof-check receipt.
