# Fidelity comparison: Finite-State-Probability-Simplex

Auditor: codex. Date: 2026-11-28. No other system's comparison was read.

## Source premises reconstructed before inspecting Lean bodies

The cited finite-state papers are absent under literature/. Checked https://arxiv.org/pdf/1203.3173, §2 p. 3, and https://arxiv.org/pdf/0903.1620, §1 p. 2. The simplex consists of all real state weights that are coordinatewise nonnegative and have sum one. Its boundary is included. The type is a subset of real vectors, not just the affine mass-one hyperplane. Probability distributions exist for nonempty state sets; the empty-state case has no such vector.

Verdict: PASS — the note and Lean give exactly the closed probability simplex, with the empty-state boundary case handled correctly.

## Binder table

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| universe of ι | typing | Index-type universe. |
| ι : Type | typing | Finite labels in place of numbered states. |
| Fintype ι | standing | Finite state set. |
| m : ι → real in set-builder | source | Candidate population vector. |
| i : ι in nonnegativity | source | Every state. |
| 0 ≤ m i | source | Nonnegative masses, including zero. |
| i : ι in sum | typing | Finite-sum index. |
| sum_i m i = 1 | source | Total mass exactly one. |

No project structure or hidden hypothesis is involved.

## Comparisons and definition verdicts

The note and Lean both use `{m | (∀ i, 0 ≤ m i) ∧ ∑ i, m i = 1}` in `lean/MFG/Spec/FiniteState/Basic.lean`. This is the simplex in both checked author preprints. It does not replace the simplex by its interior, by a positive cone, or by the mass-one hyperplane. Upper bounds m_i≤1 follow from the displayed constraints and are not additional assumptions. Finite functions are equivalent to the source's numbered vectors by any enumeration, and the condition is independent of which enumeration is used.

- Body: PASS. Both necessary and sufficient constraints are present.
- Carrier/type: PASS. A set of real coordinate vectors, exactly as in the source.
- Representative independence: PASS. Pointwise vectors and finite sums have no representative ambiguity.
- Characterization: PASS. Membership means precisely a probability distribution on the finite labels.
- Arbitrary choice: PASS. No choice of enumeration is stored in the value; no default occurs.

On a nonempty state space a Dirac vector has nonnegative entries and sum one. On two states, (0,1) is included and (-1,2) and (0,0) are excluded. On the empty state space the sole vector has sum zero, so the simplex is empty, exactly as the note says. Hence the empty case is not a spurious probability witness. There is no derivative, integral, inverse, or quotient. No vector-space generality or weak compactness claim is being made by the definition. The analytic known traps do not occur. The statement is readable and is the actual distribution carrier needed by the finite-state theory. The narrative module-location sentence is stale but the mathematical statement and generated location agree with Lean. Journal pinpoint pagination was not checked because those PDFs are absent; the author-preprint formulas were checked directly.


## Mechanical warnings and scope of this audit

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this declaration and no argument-free Prop warning in its closure. Its two failures concern stale generated book editions; its five task-status warnings concern other papers. These do not certify or refute this statement. The relevant definition closure was inspected directly. No other comparison, seeded-answer fixture, audit-record command, or git-writing command was used. This is a fidelity audit, not a new build or proof-check receipt.
