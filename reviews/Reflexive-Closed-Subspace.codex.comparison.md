# Independent fidelity comparison (codex, 2026-11-27)

## Source reconstruction, recorded before reading the note body or Lean

Only citation metadata was consulted to locate sources. No other system's comparison or seeded-test answer was read. Bibliography keys were checked against `bibliography/mfgv10_nn.bib`; the Brezis key ending in 2010 identifies the 2011 Springer book in `literature/books/foundations/Brezis2011.pdf`.

Standing conventions: real scalars; continuous linear dual E'; weak convergence means convergence against every member of that dual, not weak-star convergence. Norm convergence uses the original norm. Chapter 3 works with Banach spaces unless explicitly stated otherwise. Brezis Proposition 3.20, p. 70: for every reflexive Banach E and every closed linear subspace M⊆E, M with its inherited norm is reflexive. The dual on M is its full continuous dual, obtained by restriction via Hahn-Banach, not merely a prespecified family of functionals. No projection onto M is assumed. Each bidual element has its own representing vector in M.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe parameter(s) | typing | Type universes do not restrict the mathematical spaces. |
| X : Type* | standing | Real normed carrier; completeness follows from surjective canonical isometry. |
| [NormedAddCommGroup X] | standing | The normed additive group underlying the Banach space. |
| [NormedSpace ℝ X] | standing | Real scalar convention. |
| hX : Surjective (inclusionInDoubleDual ℝ X) | source | Reflexivity by the canonical bidual map, not by some arbitrary embedding. |
| S : Submodule ℝ X | source | Arbitrary real linear subspace, with inherited norm. |
| hS : IsClosed (S : Set X) | source | Closedness in the norm topology of X. |
| Φ : StrongDual ℝ (StrongDual ℝ S), unfolded conclusion | source | Every continuous bidual functional on S. |
| s : S with J_S s=Φ, unfolded existential | source | The representing vector belongs to S and may depend on Φ. |

Verdict: PASS

## Source against note; note against Lean

This is exactly Brezis Proposition 3.20. The production statement in `Reflexive.lean` and the challenge agree, including norm closedness and the genuine subspace type S in the conclusion. There is no complementability or bounded-projection assumption. Although no `CompleteSpace X` instance is listed, surjective canonical evaluation is an isometry onto the complete bidual and implies completeness. Thus the note's formulation is equivalent to the source Banach-space setting.

## Independent proof and dependencies

For Φ∈S'', restrict X-functionals to S and compose with Φ to obtain an element of X''. Reflexivity represents it by x∈X. If x were outside S, closed-subspace Hahn–Banach would give a continuous X-functional vanishing on S but nonzero at x, a contradiction. Hence x∈S. Hahn–Banach extends each S-functional to X, proving that evaluation at this x equals Φ on the full dual of S. The representing vector depends on Φ and S; no single vector represents all bidual functionals.

## Definitions, non-vacuity and known traps

`Submodule` is Mathlib's linear subspace bundle with its carrier and zero/addition/scalar closure laws; these are exactly the source's linear-subspace condition. It is not a project-defined structure hiding another analytic premise. The canonical bidual map is evaluation against the continuous dual, checked in Mathlib `DoubleDual.lean`, not algebraic biduality or a chosen isomorphism.

S={0} and S=X in X=ℝ are non-vacuous examples. Closedness cannot be omitted: the finitely supported sequences c00 in ℓ2 form a dense incomplete subspace; their canonical bidual inclusion is not onto. No totalized calculus, integral, limsup or quotient representatives occur in the statement. There is no unsupported vector-valued Lp duality or inference of weak subsequences from L1 boundedness. The target proves reflexivity of the subspace itself and is as strong as the promised result.

## Mechanical warnings and audit limits

`python3 tools/mfg.py coherence` completed with no warning naming this statement and no zero-argument Prop warning for its closure. It exited 1 because the built book edition and `docs/ledger.csv` are out of date. The three task warnings concerned GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; the aggregate notice reported 388 upstream declarations without notes. Those are not hidden hypotheses of this theorem. Nothing was regenerated. This is a fidelity audit, not a new kernel replay or proof approval; the actual production and challenge texts were inspected. No other comparison was read.

Final mechanical cross-check: the production and challenge declaration signatures are textually identical after whitespace normalization. The repository's `comparison_verdict` and `comparison_table_problems` validators accept this report's single verdict and binder table. These are read-only checks, not audit-recording commands.
