# Fidelity comparison: Reflexive-Iff-Dual-Reflexive

Auditor: codex. Source-first reconstruction recorded before reading the note body, Lean declaration, or challenge.

## Source premises and quantifiers

Brezis (2011), Corollary 3.21, pp.70–71, with the definition of reflexivity in §3.5, p.67. For every real Banach space E, E is reflexive if and only if its continuous norm dual E′ is reflexive. Reflexivity means surjectivity of the canonical evaluation injection J_E:E→E′′, J_E(x)(f)=f(x), not merely existence of some isomorphism E≅E′′. The forward direction requires every Φ∈E′′′ to be evaluation at some f∈E′; the reverse requires every ξ∈E′′ to be evaluation at some x∈E. Witnesses may depend on the given functional. Neither direction assumes separability or finite dimension.

Source inspected: `literature/books/foundations/Brezis2011.pdf`; citation key `brezisFunctionalAnalysisSobolev2010` resolves in `bibliography/mfgv10_nn.bib` to this 2011 book (the key is unchanged).


## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level of `E` | typing | Lean universe bookkeeping. |
| `{E : Type*}` | source | Arbitrary space E of Corollary 3.21. |
| `[NormedAddCommGroup E]` | standing | Normed additive part of a Banach space. |
| `[NormedSpace ℝ E]` | standing | Source's real scalar convention. |
| `[CompleteSpace E]` | source | E is explicitly Banach. |
| `ξ : E′′` in left-hand surjectivity | source | Every bidual functional must be evaluation. |
| `x : E` witnessing that surjectivity | source | Representing vector may depend on ξ. |
| `Φ : E′′′` in right-hand surjectivity | source | Every triple-dual functional must be evaluation on E′. |
| `f : E′` witnessing that surjectivity | source | Representing functional may depend on Φ. |

The two surjectivity predicates are the two sides of an equivalence, not unconditional input assumptions. `StrongDual` and the canonical embedding are upstream definitions; no project-defined structures or fields are involved.

## Source, note, and Lean

The citation is exactly Corollary 3.21, printed pp.70–71, and the note preserves the real Banach setting and both directions. The note spells out canonical surjectivity, answering Brezis's warning in §3.5 that an arbitrary isometric isomorphism E≅E′′ is insufficient. The production theorem `lean/AnalysisBase/FunctionalAnalysis/Kakutani.lean:163` and challenge `Challenges/AnalysisBase/FunctionalAnalysis/Kakutani.lean:39` have identical substantive signatures. Completeness is present; no separability, finite-dimensionality, or reflexivity of an unrelated space is hidden among the inputs.

Independent proof: if J_E is onto and Φ∈E′′′, set f=Φ∘J_E. For ξ=J_E x, Φ(ξ)=f(x)=ξ(f), so Φ=J_{E′}f. Conversely, if E′ is reflexive, this direction makes E′′ reflexive. J_E is an isometry, and completeness of E makes J_E(E) a closed subspace of E′′. Closed subspaces of reflexive spaces are reflexive; the canonical-compatible isometric isomorphism E→J_E(E) transfers that property to E. Thus the equivalence is the full source theorem, not merely one implication.

Witnesses are local to their respective surjectivity claims: x may depend on ξ, and f may depend on Φ. No single universal representing vector is asserted, and no arbitrary isomorphism is substituted for evaluation. No constants appear.

## Definitions, vacuity, junk values, and traps

Definition-body check: PASS. Mathlib's `inclusionInDoubleDual` is `ContinuousLinearMap.apply`, and `dual_def` gives J_E(x)(f)=f(x). Carrier/type check: PASS. `StrongDual ℝ E` is E→L[ℝ]ℝ with its norm topology, not the weak dual or algebraic dual. Representative independence: PASS; no representative quotient is involved. Characterization check: PASS; both sides mean precisely the source's canonical reflexivity. Arbitrary-choice check: PASS; there is no chosen equivalence or fallback map in the statement.

E=ℝ provides a non-vacuous example with both sides true, as do all finite-dimensional real normed spaces. The zero space is allowed and both embeddings are onto there. For an infinite-dimensional diagnostic, E=ℓ¹ has neither E nor its dual ℓ∞ reflexive; the iff does not turn general duals reflexive. The Banach hypothesis is meaningful: a proper dense incomplete subspace c₀₀ of ℓ² has reflexive dual ℓ² but is not canonically onto its bidual. The present statement excludes that counterexample by `[CompleteSpace E]`.

No integrals, derivatives, quotient norm infima, or divisions occur in the target. There is no L∞-dual-as-L¹ identification, no assertion about arbitrary L¹-bounded sequences, and no compact-support or vector-target issue. The standard Banach vocabulary is readable and fits §14's registered-book use.

## Mechanical warnings

The root auditor ran read-only `python3 tools/mfg.py coherence` for this batch. It exited 1 because the built book edition is out of date. Its only open-task warnings concerned unrelated GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, and GPSM16-Lemma-Parameters; it also summarized 331 upstream declarations without notes. It emitted no statement-specific warning for this note and no zero-argument `Prop` warning for its statement closure. These unrelated repository findings do not supply a premise or alter this statement. No build or ledger write was performed for this comparison.

Verdict: PASS — Canonical reflexivity, completeness, and both implications agree with Brezis Corollary 3.21 and the note.
