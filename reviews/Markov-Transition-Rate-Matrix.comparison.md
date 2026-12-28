# Fidelity comparison: Markov-Transition-Rate-Matrix

Auditor: codex. Source premises recorded before opening Lean or challenge; no other comparison consulted.

## Source reconstruction (premises first)

The cited Gomes–Mohr–Souza paper is absent from literature/. Checked the authors' accessible preprint https://arxiv.org/pdf/1203.3173, §2.1, PDF p.4. At each fixed time, β is a real d×d transition matrix, β_ij≥0 for i≠j and β_ii=−∑_{j≠i}β_ij. Thus all row sums vanish; the forward equation uses ∑_j θ_jβ_ji. Time-dependence belongs to the evolution problem, not to the predicate on a single matrix. Universally quantify a finite state count d, matrix Q, and row/column indices. No strict positivity, irreducibility, symmetry, column-sum condition, or invariant distribution is part of the definition. The zero generator and absorbing states are allowed. The preprint verifies the convention, but not the note's final-publication page number.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe u | typing | Carrier universe. |
| ι : Type u | ruled | plan.md section 14: finite indexing instead of {1,…,d}; relabeling argument below. |
| Fintype ι | source | Finite set of states, with an enumeration for the sum. |
| Q : ι → ι → ℝ | source | Real rate matrix at a fixed time. |
| i in the off-diagonal clause | source | Every origin state. |
| j in the off-diagonal clause | source | Every destination state. |
| i ≠ j | source | Nonnegativity is imposed only off the diagonal. |
| 0 ≤ Q i j | source | Nonnegative jump rates. |
| i in the row-sum clause | source | Every row. |
| j in ∑ j, Q i j | typing | Finite summation index. |
| ∑ j, Q i j = 0 | source | Equivalent to the source's formula for the diagonal. |

No project-defined bundle occurs. Fintype's finite enumeration and completeness of that enumeration are representation data, not extra stochastic hypotheses. There is no hidden `Nonempty`, irreducibility, stationarity or probability-vector premise.

## Source → note → Lean

The definition's actual body at `lean/MFG/Spec/FiniteState/Basic.lean:64` is exactly `(∀ i j, i ≠ j → 0 ≤ Q i j) ∧ ∀ i, ∑ j, Q i j = 0`. The note's Statement matches it. There is no challenge for this definition. Its Fidelity paragraph's assertion that the definition is still outside Spec is stale; the source module has moved to Spec, as recorded in docs/SPEC_CHANGES.md. That locator does not change its mathematical meaning.

The source's row convention was checked in [Gomes–Mohr–Souza, §2.1](https://arxiv.org/pdf/1203.3173): rates are indexed from i to j, and the forward equation sums θ_j Q_ji. Splitting the finite row sum at its diagonal yields Q_ii=−∑_{j≠i}Q_ij, exactly the source formula. Conversely that formula implies the row sum is zero. An arbitrary finite index type transports to Fin(card ι) by a bijection; both inequalities and sums are invariant under relabeling. This justifies the section-14 finite-dimensional generalization. The empty finite set is a legitimate empty matrix, not a hidden contradiction; applications requiring a probability distribution can separately assume nonemptiness.

## Separate definition verdicts

- **Body: PASS.** Precisely nonnegative off-diagonal entries and zero row sums; no column/row reversal or missing diagonal constraint.
- **Carrier/type: PASS.** A Prop about a finite real square matrix. All rates are finite real numbers; the result does not accidentally admit ENNReal infinity.
- **Independence of representatives: PASS.** Entries are actual reals and the index set is not a quotient. Different finite enumerations give the same sum; a state relabeling preserves the predicate.
- **Characterization: PASS.** The two clauses are equivalent to the source's diagonal formula and off-diagonal positivity. Equivalently, for any such finite matrix, choose c≥max_i(−Q_ii), so Q+cI has nonnegative entries and exp(tQ)=exp(−ct)exp(t(Q+cI)) is nonnegative for t≥0, with row sums 1 since Q·1=0. Conversely the derivative at zero of a differentiable stochastic semigroup has these clauses. Thus this is the generator condition, not mere consistency with some examples.
- **Arbitrary choice/defaults: PASS.** No `Classical.choose`, totalized inverse, derivative or integral appears in the body.

The zero matrix and [[−a,a],[b,−b]] with a,b≥0 are witnesses. With a≠b the column sums need not vanish, checking the orientation. A one-state matrix must be zero. This is a readable definition with no endpoint, duality, compact-support or weak-compactness issue.

Verdict: PASS — the definition exactly captures the source's finite-state generator convention, independently of indexing.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this target or an argument-free project `Prop` in its statement closure. Its two failures were the pre-existing generated book and ledger being out of date; five open-task warnings concerned other notes. No audit/approval command or writing Git command was run. This is a fidelity review of the source, current Lean text and challenge where present, not a new kernel replay. No other system's comparison was read.
