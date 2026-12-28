# Fidelity comparison: Finite-State-Difference-Vector

Auditor: codex. Date: 2026-11-28. No other system's comparison was read.

## Source premises reconstructed before inspecting Lean bodies

The 2013 article is absent under literature/. Checked the authors' preprint https://arxiv.org/pdf/1203.3173, §2.4 p. 5. For every real state-value vector z and state i, Delta_i z has jth coordinate z_j-z_i, including zero at j=i. The sign is fixed by the generator sum nu_ij(phi_j-phi_i). No positivity, probability normalization or regularity is required of z.

Verdict: PASS — the mathematical statement and Lean body reproduce the source difference operator; the claimed source indexing discrepancy should be removed from the explanatory text.

## Binder table

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| universe of ι | typing | Index universe. |
| ι : Type | typing | Labels; a pointwise coordinate difference needs no finiteness proof. |
| u : ι → real | source | Arbitrary real state-value vector. |
| i : ι | source | Base state. |
| j : ι, body lambda | source | Coordinate of the difference vector. |

No structure, implicit probability constraint, or Fintype instance is used.

## Comparisons and definition verdicts

The body in `lean/MFG/Spec/FiniteState/Basic.lean` is `fun j => u j - u i`, exactly the displayed note formula. The sign agrees with the source generator. The lack of a Fintype assumption is not a change to an MFG theorem: subtraction of two coordinates is meaningful on any index set, and restricting to a finite set yields the literal source definition without a new hypothesis or conclusion.

- Body: PASS. Destination minus base, including a zero diagonal.
- Carrier/type: PASS. An ordinary real-valued vector indexed by the same type.
- Representative independence: PASS. Extensional equality of u suffices, and adding any common constant leaves the vector unchanged.
- Characterization: PASS. For every j it is the value difference from i. The definition is not just a vector satisfying some weaker necessary constraint.
- Arbitrary choice: PASS. No choice or fallback is involved.

For u=(2,5), the base-first difference is (0,3), ruling out a sign reversal. Constant vectors give zero. If ι is empty there is no i at which to request a difference; if ι is a singleton the result is zero. No integrals, derivatives, division or hidden assertions occur. This is a readable pointwise definition, not a weakened optimal-control theorem; the four analytic known traps do not apply.

**Citation qualification.** The note's claim that the 2013 source indexes only j≠i is not supported by the inspected author version: §2.4 p. 5 explicitly defines a full d-vector, including the zero coordinate. Thus the Lean formula is even closer to that source than the note suggests. Correct the Fidelity explanation and verify journal numbering against the published copy when available. This provenance error does not change the Statement's mathematical characterization. The old module-location sentence is also stale.


## Mechanical warnings and scope of this audit

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this declaration and no argument-free Prop warning in its closure. Its two failures concern stale generated book editions; its five task-status warnings concern other papers. These do not certify or refute this statement. The relevant definition closure was inspected directly. No other comparison, seeded-answer fixture, audit-record command, or git-writing command was used. This is a fidelity audit, not a new build or proof-check receipt.
