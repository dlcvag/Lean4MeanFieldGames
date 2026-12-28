# Fidelity comparison: Subspace-Dual-Quotient-Isometry

Auditor: codex. Date: 2026-11-23.

## Source reconstruction, recorded before opening the note body or Lean

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations (2011), §11.2, Proposition 11.10, pp. 353–355, in `literature/books/foundations/Brezis2011.pdf`. The bibliography key `brezisFunctionalAnalysisSobolev2010` resolves to this 2011 edition. Section 11.2 fixes a Banach space E and a closed linear subspace M; scalars are real (the complex modifications start in §11.4). For every such E,M, write E′ for the continuous dual, M⊥ = {f ∈ E′ : ∀x ∈ M, f(x)=0}, and use the quotient norm inf{‖f−g‖ : g∈M⊥}. The restriction T(f)=f|M has kernel M⊥ and is onto M′ by Hahn–Banach. The canonical induced operator T̃:E′/M⊥→M′ is linear, bijective, and preserves every norm. The assertion is about this specific map, including T̃([f])=f|M, rather than merely existence of unrelated isometric spaces. No constants are quantified. Completeness appears in the source setting, although the displayed Hahn–Banach proof itself uses only normed-space structure.

These source premises were recorded before examining the note body, production declaration, or challenge. The citation-bearing front matter was inspected to locate the source.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Universe polymorphism, no mathematical restriction. |
| `{E : Type u_1}` | source | The source's arbitrary space. |
| `[NormedAddCommGroup E]` | ruled | Normed rather than Banach setting, `plan.md` section 14; justified below. |
| `[NormedSpace ℝ E]` | standing | Real scalars and their norm compatibility. |
| `(M : Submodule ℝ E)` | source | Arbitrary linear subspace, including zero and whole space. |
| `(hM : IsClosed (M : Set E))` | source | Source expressly assumes closedness. |
| `∀ f : StrongDual ℝ E` in the norm identity | source | Every continuous functional, before passing to its coset. |
| `∃ e : (E′ / M⊥) ≃ₗᵢ[ℝ] M′` | source | Canonical bijective linear isometry in Proposition 11.10. |
| `∀ f : StrongDual ℝ E` in the compatibility identity | source | Identifies e with restriction on every representative. |
| `x : E` in the expanded annihilator | standing | Every vector in the vanishing condition. |
| `x ∈ M` in the expanded annihilator | standing | Restricts vanishing to the given subspace. |

There are no project-defined structures or bundles in the statement. `Submodule`, `StrongDual`, `LinearIsometryEquiv`, the quotient and the pairing are upstream Mathlib objects; their fields express exactly linearity, norm preservation and invertibility, rather than adding an unadvertised analytic premise.

## Source, note and formal statement

The note accurately names and explains the normed-space generalization. The production declaration at `lean/AnalysisBase/FunctionalAnalysis/Quotients.lean:140` and challenge at `Challenges/AnalysisBase/FunctionalAnalysis/Quotients.lean:33` have identical binders and conclusions. The kernel equality, all-functionals norm equality and compatible isometric equivalence are all present; notably e is a `≃ₗᵢ`, not merely an embedding. Its compatibility condition removes the possible weakness of asserting only that the spaces happen to be isometric. The closedness hypothesis is unnecessary for this particular dual identification, but is expressly in the source and is not an invented restriction.

Independent proof of the generalized setting, under `plan.md` section 14: define R(f)=f|M. It has kernel M⊥, and Hahn–Banach on a real normed space makes it onto M′ without completeness. Restriction is contractive, so ‖Rf‖≤inf{‖f−g‖:g∈M⊥}. Extend Rf to h with ‖h‖=‖Rf‖; then f−h∈M⊥, giving the reverse inequality. Thus the induced map on cosets is the required linear isometric bijection. This directly serves the registered book's duality result in the functional-analysis setting allowed by section 14. No choice of a norm-preserving extension affects the resulting coset.

Definition checks: Mathlib `topDualPairing` evaluates a continuous functional on a vector. Its flip in `M.orthogonalBilin` gives exactly ∀x∈M, f(x)=0. `precomp ℝ M.subtypeL` gives restriction with the intended domain and codomain. `StrongDual` uses the operator norm. The quotient norm is the infimum over representatives; the set is nonempty and bounded below by zero. The annihilator is closed, being an intersection of kernels of continuous evaluations, so the quotient is a genuine normed quotient. Body, carrier, independence of representatives, characterization and independence of arbitrary choice all agree with the source. This is a theorem audit, not a separate approval record for these upstream definitions.

The witness e depends only on E,M and their given structures, and is uniquely determined by e([f])=f|M. There is no f-dependent choice hidden in the existential. Nonvacuity includes E=ℝ² with M a coordinate axis; M=0 and M=E also give the correct degenerate identifications. No derivative, integral or division occurs, and no empty-infimum fallback is used. No improper L∞ dual identification, vector-target assumption or weak-sequential-compactness claim is made. The conclusion is the full named isometry result, with readable mathematical hypotheses.

## Mechanical checks and verdict

The read-only `python3 tools/mfg.py coherence` run for this audit emitted no warning for this statement and no argument-free `Prop` warning in its closure. The overall command exited 1 because the built book edition is out of date; its open-task warnings concern GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, not this theorem. The global upstream-declarations-without-notes count is informational. No build or audit-recording command was run, and this comparison does not claim a new kernel check. Source and challenge signatures were inspected directly.

Verdict: PASS

The note and formal target agree with the cited result in their explicitly stated setting; all hypotheses are accounted for above, and the stated restriction or generalization, where applicable, is justified under the project rules. No counterexample to the audited statement or mismatch was found.
