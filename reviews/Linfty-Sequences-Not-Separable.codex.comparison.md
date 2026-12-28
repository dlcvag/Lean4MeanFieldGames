# Fidelity comparison: Linfty-Sequences-Not-Separable

Auditor: codex. Date: 2026-11-23.

## Source premises recorded before Lean

Source checked: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), section 11.3, Proposition 11.17, printed pp. 357--358, in `literature/books/foundations/Brezis2011.pdf`; bibliography key `brezisFunctionalAnalysisSobolev2010` records year 2011. Before reading the note body, challenge, or implementation, I reconstruct: the space ell-infinity consists of all bounded real sequences indexed by the positive integers, with norm sup_k |x_k|, and it has no countable norm-dense subset. Equivalently every countable subset A has a bounded sequence b whose distance from every member of A is at least 1. The source enumerates A=(a^k) and chooses b_k = a^k_k+1 if |a^k_k|<=1, and b_k=0 otherwise; this is uniformly bounded by 2 and separates it from every a^k. The statement is unconditional, concerns the norm topology and not the product topology, and has no varying constants or hypotheses.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| No theorem binders or hypotheses | typing | This is a closed assertion, not an implication from a hidden proposition. |
| Fixed index type `ℕ` | standing | Reindexing the source's positive integers by n -> n+1 is an isometric bijection. |
| Fixed target `ℝ` | standing | The source's real sequence space. |
| Fixed exponent `∞` and the norm topology on `lp` | source | Bounded sequences equipped with the supremum norm, precisely Proposition 11.17. |

No project-defined bundle or structure occurs, and there is no assumed nullary `Prop`.

## Source, note, and Lean

The note accurately identifies the space and its norm topology. The challenge and production theorem both assert `¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) ∞)` with no premises. Indexing from zero rather than one changes neither the carrier up to isometry nor separability. This is the full proposition, not nonseparability of a chosen subset or under an added hypothesis.

I checked upstream `Memℓp` and `lp`: at p=∞ membership is exactly boundedness above of the coordinate norms; the carrier is the subtype of all such sequences. The norm is the supremum norm, as also witnessed by the coordinate-norm inequality used in the implementation. There is no a.e. quotient here, no summability requirement, and no accidental product topology. Membership rules out the junk value of a supremum of an unbounded set. Representation is pointwise and the subtype proof does not change a sequence's norm. Thus the carrier and meaning are exact and independent of choices.

Independent mathematical check: if a countable dense sequence a_n existed, put b_n=-1 when (a_n)_n>=0 and b_n=1 otherwise. Then b is bounded by 1, while |b_n-(a_n)_n|>=1. Hence ||b-a_n||∞>=1 for every n, contradicting density. This is the implementation's equivalent variant of the printed diagonal proof, not an extra premise. The space is inhabited by zero and nontrivial, so the claim is not empty-type behavior.

There are no constants or existential witnesses in the conclusion. The separating witness used in the proof may depend on the entire proposed dense sequence; the fixed distance 1 is uniform in n, just as in the source. No integrals, derivatives, divisions, scalar-duality identification, support issue or L¹ weak-compactness claim occurs. Completeness is inherited from the actual real sequence space; no vector-valued assertion has been generalized without hypotheses.

## Mechanical warnings and scope of check

The parent auditor ran `python3 tools/mfg.py coherence` read-only on this checkout. It emitted no warning for this declaration and no nullary-`Prop` warning for its statement closure. The command's nonzero result was an unrelated stale generated book; unrelated open-task/upstream-coverage warnings do not supply hypotheses here. I inspected the cited source, note, challenge, implementation signature and relevant upstream definitions. This is a fidelity audit, not a fresh kernel replay. I did not read another comparison, run an audit-recording command, or change the statement.

Verdict: PASS

The closed theorem is exactly the source's nonseparability assertion for the real bounded-sequence space with its supremum norm.
