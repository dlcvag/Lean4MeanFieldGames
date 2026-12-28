# Fidelity comparison: Maximal-Monotone-Linear-Operator

Auditor: codex. Sources and premises recorded before opening the Lean declaration or challenge; no other comparison consulted.

## Source reconstruction (premises first)

Brezis, literature/books/foundations/Brezis2011.pdf, Chapter 7, §7.1 definition, printed p.181. H is a real Hilbert space throughout. Universally quantify an unbounded linear operator A:D(A)⊆H→H, where D(A) is a linear subspace; density or closedness is not assumed in this definition. Monotonicity means (Av,v)≥0 for every v∈D(A). Maximal monotonicity adds: for every f∈H there exists u∈D(A) with u+Au=f. No arbitrary extension of A outside D(A) is involved. This is the range characterization for linear operators, not an assumption that all nonlinear maximal-monotone graphs have dense domain.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe u | typing | Carrier universe. |
| H : Type u | source | Ambient real linear space. |
| NormedAddCommGroup H | standing | Additive and norm structure of the source Hilbert space. |
| InnerProductSpace ℝ H | ruled | plan.md section 14: the range-based definition itself uses only inner-product structure; scope checked below. |
| A : H →ₗ.[ℝ] H | source | Unbounded linear operator with a specified linear domain. |
| A.domain : Submodule ℝ H | source | Domain is a linear subspace, without density or closedness assumed. |
| A.toFun : A.domain →ₗ[ℝ] H | source | Linear map on its domain. |
| Additivity and scalar-linearity in A.toFun | source | Meaning of “linear operator.” |
| IsMonotoneLinear A | source | The first conjunct, expanded in the next two rows. |
| v : A.domain | source | Every vector of the actual domain. |
| 0 ≤ inner (A v) v | source | Monotonicity for linear A. |
| f : H | source | Every right-hand side. |
| ∃ u : A.domain | source | Domain solution, not an arbitrary ambient vector. |
| u + A u = f | source | Surjectivity of I+A. |

`IsMonotoneLinear` and `IsMaximalMonotoneLinear` are the only project-defined predicates in this closure; their complete bodies are expanded above. `LinearPMap` is upstream Mathlib, but its domain and function fields were inspected as well.

## Source → note → Lean

Read `lean/AnalysisBase/Spec/Monotone/Linear.lean:34` and `:44`. The body is precisely the source's two clauses. The note says “real inner product space” and explicitly defines maximal monotonicity by these clauses, so it does not silently claim Hilbert completeness in the Lean type.

The source is set on a Hilbert space. Omitting completeness from this range-based definition is meaningful under section 14: no limit or existence theorem is asserted merely by defining the predicate. On any inner-product space, linearity makes `(Av,v)≥0` equivalent to the usual two-point monotonicity. The range condition also implies graph maximality without completeness: if (x,y) is monotonically related to the graph, solve u+Au=x+y; then x−u=Au−y and monotonicity gives −‖x−u‖²≥0, so x=u,y=Au. On Hilbert spaces the source's range characterization is exactly the intended notion. The predicate is explicitly the range-based notion outside that setting; one must not infer the converse “every graph-maximal operator on any incomplete space has full I+A range.” The note's body does not make that claim. The resolvent/density theorem audited separately restores `[CompleteSpace H]`.

## Separate definition verdicts

- **Body: PASS.** Exactly monotonicity plus I+A surjectivity. Neither density nor a theorem about the resolvent is smuggled into the assumptions.
- **Carrier/type: PASS.** Prop on a partial linear operator with submodule domain. The source formula extends coherently to inner-product spaces; the note explicitly states this carrier rather than calling it a Hilbert space.
- **Independence of representatives: PASS.** A is applied to a domain subtype. Equality of membership proofs cannot affect values; there is no choice of an extension off the domain.
- **Characterization: PASS in the stated range-based convention.** It is the source's actual definition on Hilbert spaces, not just a sufficient example-producing condition. The qualification about incomplete spaces above is essential; no equivalence with a different incomplete-space graph definition is asserted.
- **Arbitrary choice/defaults: PASS.** No `Classical.choose`, conditional fallback or inverse occurs in this definition. The existential u is mathematical surjectivity, not an arbitrary selected value.

For A=0 on the whole space, use u=f. For A=I, use u=f/2; both monotonicity clauses hold. A zero operator on a proper domain fails surjectivity, showing that the domain is not ignored. No integrals, derivatives or potentially vanishing parameter denominators enter. The note's informal sentence about semigroup generators should be read with the customary sign: −A generates the contraction semigroup, not generally A (A=I is a quick sign check). This does not affect its audited Statement or definition.

Verdict: PASS — the precise range-based definition matches Brezis, with an explicit inner-product carrier and no hidden density, closure or choice premise.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this target or an argument-free project `Prop` in its statement closure. Its two failures were the pre-existing generated book and ledger being out of date; five open-task warnings concerned other notes. No audit/approval command or writing Git command was run. This is a fidelity review of the source, current Lean text and challenge where present, not a new kernel replay. No other system's comparison was read.
